# Runtime and storage assumptions

<!-- audience: maintainers -->

## Runtime assumptions

Deployment must use the selected supported 64-bit, little-endian .NET 11 profile. Feature flags
describe runtime/OS-visible availability and remain fixed during execution. ISA-specific operations
require their features; portable operations use software semantics. Profile validity is checked,
but the verifier does not discover a deployment's actual CPU, runtime or resource availability.
See [runtime profiles](RUNTIME-PROFILES.md).

The [self-admission report](COMPILER-COVERAGE.md#self-admission) helps prioritize library types.
To rank them, group rejected external and unsupported virtual calls by declaring type across generic
instantiations and count distinct blocked entry signatures per type. `System.String` and `List<T>`
both affect many entries. The report counts remaining blockers, including unsupported overloads
and element types.

Lean runs specifications of selected [list](#lists) and [string](#created-strings) operations.
Proofs assume the .NET implementations agree with these specifications. CI checks particular
inputs by running the same compiled methods on .NET and in Lean.
I/O and environment effects outside the profile and the explicit inputs below require separate
assumptions in a caller's proof. Extraction rejects live external calls without a model or link.

`IntPtr.Size`, `UIntPtr.Size` and `System.Environment.Is64BitProcess` use the profile's required
64-bit process assumption. The interpreter runs their calls as constant models returning 8, 8 and true.
Hardware getter models read their named flag from the method's profile, including a false flag.

`RuntimeHelpers.IsReferenceOrContainsReferences<T>()` returns `false` only for supported primitive
integers, booleans, characters, integer enums and vectors, or a reference-free aggregate admitted
by the layout validator. Closed generic and padded aggregates use that same validator. A byref-like
aggregate is admissible when its validated fields contain neither references nor byrefs; spans,
structs with span fields, arrays, classes, open generic arguments and unsupported storage are
rejected. The query establishes
neither initialized padding nor memory access, lifetime or escape authority.

The call keeps its member reference. The runtime model checks the open declaration and closed
signature, then reads the queried element through the indexed layout reader. Feature-flow
validation uses the same storage test to propagate zero. An aggregate must match the raw
layout identity at its index. The deployment's runtime helper must agree with this classification of
references and byrefs.

`RuntimeHelpers.TryEnsureSufficientExecutionStack()` asks whether the thread has stack to spare.
The model has no stack depth, so each call takes the next answer the caller supplies in the pool
state and pushes `1` or `0`. A proof about a method that probes therefore holds for both answers,
and a call with no answer supplied faults as unsupported. The call has no other effect.

| Area | Model convention / deployment premise | Excluded claim |
| --- | --- | --- |
| Numeric operations | Bit-vector wrapping; checked arithmetic/conversions use mathematical bounds; signed division truncates toward zero | Floating-point conversion and arbitrary CLI/runtime behavior |
| Native integers | 64-bit representation; metadata-bound native/int32 widening, with zero extension for unsigned checked arithmetic | Native/int64 arithmetic mixtures, numeric fabrication of references |
| Mixed unsigned branches | Native/int32 unsigned conditional branches require explicit conversions | A uniform implicit widening rule: CoreCLR argument/constant provenance can affect the result |
| Signed minimum remainder -1 | Overflow, matching the admitted runtime behavior | Architecture-independent CLI success for that input |
| Ordinary memory access | Alignment 1 on admitted CoreCLR x64/ARM64 normal memory | Portable natural alignment, device memory, volatile/atomic/concurrent execution |
| Initialization | `initobj` and zero-initialized homes clear the full reference-free layout, including padding | Unknown locals being readable before a write |
| Resources | Requested modeled stack/heap storage can be supplied by the runtime | Absence of physical stack/heap exhaustion |

The [native runtime evidence](evidence/native/README.md) records exact CIL, inputs, outputs, runtime
and binary hashes on pinned x64/ARM64 binaries. It is differential evidence; it is neither a CLR
proof nor a reproducible source-to-binary build. Small integers use i32 stack values; narrow
stores truncate and loads/returns sign- or zero-extend by the declared type. Boolean bytes need
not be canonical.

### Pointer element offsets

`Unsafe.Add<T>(void*, int)` and `Unsafe.Subtract<T>(void*, int)` use the same checked,
allocation-relative element offsets as their managed-reference counterparts. Runtime correspondence
assumes .NET 11's native-width multiplication by `sizeof(T)` followed by addition or subtraction.
They admit existing storage for supported integer,
enum, vector and reference-free aggregate types; neither fabricates addresses nor grants authority.
Negative offsets wrap at native width before the resulting reference is checked for lifetime and
bounds. Null and invalid resulting references fail. The pointer overload binds the exact external
target and generic declaration. Its signed Int32 displacement scales by the element size from
the indexed layout reader.

### Unspecified vector lanes

Portable 128-, 256- and 512-bit integer vector bitwise operators, whole-vector equality, `Zero` and
`AllBitsSet` share their bit-level semantics for byte, signed/unsigned 32-bit and signed/unsigned
64-bit elements. Hardware model entries bind the open declaration and external identity of each overload.
The closed reference selects its operation and arity. `runtimeModels_hardware` proves that every
hardware reference, `DivRem` among them, resolves through the rows of its own slot, and
`runtimeModels_exactHardware` that every exact-family reference resolves to `exactIntrinsic` in
every layout environment.
The decoder checks availability under the method's profile. A live unresolved or unavailable
call prevents construction of the decoded method.
Portable vector constructors and typed `Vector128` / `Vector256` reference loads and stores retain their calls.
Their model entries bind the exact external target, open declaration, closed element and operand types. Floating-point equality and unspecified-lane observations are excluded.

`v128Low64 low` represents every vector with that low lane. `checkedIntrinsic` admits only consumers
proved independent of the upper lane. These include reinterpretation, lane-zero extraction with
`GetElement(0)` or `GetLower`, the count operands of the admitted AVX2 logical shifts, 128-bit XOR
and the four ARM64 SHA3 instructions. Reinterpretation, XOR and SHA3 leave the upper lane
unspecified. Other observations,
byte stores, bitcasts, returns, constructor arguments and the arguments of a linked call reject
unspecified bits. A call without a link checks only the operands its runtime model observes, so a
call modelled as an intrinsic reads its operands as that intrinsic does. Internal
dup/pop and eligible opaque locals may forward them. `invoke_return_known` and `step_call_known`
state the boundary guarantees; a contract cannot expose an unknown lane as a concrete value.

`OpaqueLocalsValid` requires a reachable call whose runtime model is `CreateScalarUnsafe` and
independently recomputes eligibility
from raw local uses, excluding address-taken locals. Opaque by-value helper parameters are unsupported.
Agreement between the permitted consumers and the actual JIT remains a runtime assumption.
See [intrinsic semantics and coverage](SIMD.md) and the [runtime-call inventory](COMPILER-COVERAGE.md).

`runtimeModel` resolves the typed method reference of a `call` or `newobj` through a table of
model entries, searched by method name; at the leaf the entry's name, opcode and owner head are
compared and the entry resolves the whole reference. A `call` the table models keeps its call
and states no link, and the checked interpreter runs the model when the pc has no link;
`ManagedCallsValid` checks a retained call's link to another method. At a live unlinked modelled
call, `RuntimeModelsAgree` requires the same method reference and an available model. Its entry
also checks the member's calling-convention byte and its return and parameter types before
generic substitution. For an overloaded name, the closed reference selects one overload.
The validator checks that overload's declaration and raw operand, and execution uses its resolver.
An exact external operand binds the member name, target, argument counts and return flag.
A reserved name produces the opcode's hole when its overload fails to resolve. Both validation
and execution read storage, shape and aggregate alignment from the same indexed layout metadata.
The entries for `Unsafe.SizeOf`, `AreSame`, `IsAddressLessThan`,
`IsAddressGreaterThan`, `ByteOffset`, `Add`, `Subtract`, `AddByteOffset`, `SubtractByteOffset`
and `SkipInit` claim their names on the exact runtime owner. Each checks
its static generic declaration and closed operand. Each requires a sized element. For a struct,
the raw layout at the stated index must name that struct and the computed layout must exist.
`SizeOf` returns its checked byte size. The comparisons observe allocation-relative references.
`ByteOffset` returns the signed native displacement between two references in the same allocation.
Element offsets use the checked width of the selected type. Byte offsets use a unit stride.
The unsigned native overload zero-extends its offset. Subtraction wraps at native width.
`SkipInit` forms its reference without writing to it. The table also holds
the `System.Object` constructor, `Vector128.CreateScalarUnsafe(ulong)`, `GetElement<ulong>` of
`Vector128` and `Vector256`, and the integer helpers `Min`, `Max`, `Clamp`, `Abs` and
`Sign` of `System.Math` and of each integer type that declares them, the bit helpers of
`System.Numerics.BitOperations` and of each integer type that declares them, and
`BinaryPrimitives.ReverseEndianness`. A call to any of them stays a `call` in the extracted
method and steps as its model. `Unsafe.Read` and `Write` run pointer transfers at the element's
natural alignment. `ReadUnaligned` and `WriteUnaligned` run typed loads and stores at byte
alignment.
These models support integer vectors of 16, 32 and 64 bytes under every profile.
A helper entry gives the scalar intrinsic of its integer type only to a static,
non-generic reference of that owner and exact runtime assembly whose parameters and result have
that type; a bit count's result is `int` under `BitOperations` and the integer type under the
type that declares it. A model the table gives a kept call must be
available in the method's profile, and `Instruction.ProfileAgreement` reads a call through the
model its method has; `ManagedCallsValid` requires a live call of a modelled method to keep its call, and
`UnsafeCallsValid` rejects `pop` at every `call`, `calli`, `callvirt` or `newobj` site, where it
would drop the call. A proof about the models the table gives (`Extraction.runtimeModel_yields`)
holds for each entry's models.

The core span entries cover indexing, length, slicing, emptiness, pinnable references, the
empty span and implicit conversions. Both span types accept an array. A writable span also
converts to a readonly span. Each overload binds its open declaration, closed signature and
exact external target. Aggregate elements require a matching indexed layout and computed width.
Array conversions also reject byref-like elements. The three array overloads of
`System.MemoryExtensions.AsSpan<T>` bind the open method variable in the array and return
type and require the exact System.Memory target. Their calls construct writable views using
the checked array element storage and layout width.

The [MemoryMarshal entries](../CIL/Extraction/MarshalModels.lean) bind `CreateSpan` and
`CreateReadOnlySpan` to the `memoryMarshal` source of `spanFromReference`. Both factories
preserve any signed length in .NET. A negative length cannot describe the nonnegative
extent required by [`SpanView.validate`](../CIL/Safety/SpanViews.lean), so
[`negativeSpanLength`](../CIL/Safety/InstructionMemory.lean) returns `unsupported` for
either factory. That outcome cannot refute a contract. The `pointer` source represents
the pointer constructor, which throws `ArgumentOutOfRangeException` for a negative length.

The memory entries bind the byte members of `System.Memory<T>` and `System.ReadOnlyMemory<T>`
to span operations on the view the memory's `Span` gives: `Span` is the identity on that view,
and `Length`, `IsEmpty`, `Slice`, `Empty`, the array constructors and conversions and the byte
array overloads of `MemoryExtensions.AsMemory` reuse the span and array view operations, so their
bounds and exceptions are those of `ReadOnlySpan<byte>(array, start, length)`. Extracted code can
form a memory only from an array, `Empty` or `default`. A memory entry argument is supplied as a
view, which assumes the caller's memory is array-backed or default: the `Span` of a memory over a
`MemoryManager<T>` runs arbitrary code, and no proof covers such a caller. String-backed memories
are char-typed and are rejected, as are fields of memory type. Execution uses the same byte view
for a memory and its span. Lean's `ScalarFlowValid` distinguishes a memory and its address from
a span and its address, including write access. It checks each live store, call, return and
stack join against those kinds. `ObjectOperandsValid` checks the exact type of a home that a
copy, reset or in-place constructor uses. The `Span` getter changes the stack kind explicitly.

The bulk entries bind `Clear` and `Fill` on writable spans and both copy members on writable
and readonly spans. The receiver is the view on the evaluation stack. The checked memory
operation uses the closed element width for copies, fills and clears under every profile.
Both `Array.Fill<T>` overloads bind the method parameter in the open declaration and require
a primitive or enum element. The range overload also requires two int32 bounds.

The search entry binds the single-value `System.MemoryExtensions.IndexOfAnyExcept<T>` overloads over `ReadOnlySpan<T>` and `Span<T>` to their exact System.Memory targets.
It is closed over an integer type or `char`, for which the runtime's default equality is the equality of the element's bytes.
`.spanIndexOfAnyExcept width` reads the span's whole extent through `SpanView.bytes`, with read authority and initialization required for every byte.
It compares each `width`-byte element with the low `width` bytes of the operand and pushes the index the .NET method (`SpanHelpers.IndexOfAnyExcept`) returns.
The runtime stops at the first mismatch, so the model faults on some spans the runtime searches successfully, but never returns a different index.

The reversal entry binds `System.MemoryExtensions.Reverse<T>(Span<T>)`, closed over `byte`, to its exact System.Memory target.
`.spanReverse` leaves a span of at most one byte untouched, as the .NET method does before it calls `SpanHelpers.Reverse`.
For a longer span it snapshots the whole extent with read authority and writes the bytes back in reverse order with write authority.
The runtime moves uninitialized bytes without reading them as values, so the model faults on some spans the runtime reverses, but never leaves different bytes.

The runtime table binds ten static `System.Runtime.InteropServices.MemoryMarshal` members.
The open declaration distinguishes writable and readonly spans and fixes the positions of
the method parameters. The closed reference fixes their types. `transferKind?` reads the
scalar width and signedness, integer-vector width or aggregate size from the layout environment;
a struct with span fields has no transfer.
`AsBytes` and `Cast` preserve the source view's write permission. For a static span table,
the closed source type supplies the element width and the view is readonly. The model checks
the source and result extents against the same allocation.
`step_call_model` executes the memory operation bound to the resolved method.

The decoder reads the checked fold role before resolving a call.
An exact runtime `System.Type` comparison supplies its Boolean result.
The constructor of an allowlisted exception emits `nop` inside the matching throw sequence.

[C# §12.8.3](https://learn.microsoft.com/en-us/dotnet/csharp/language-reference/language-specification/expressions#1283-interpolated-string-expressions) permits several translations of a string-valued interpolation.
The [fold](SOUNDNESS-EVIDENCE.md#folded-instruction-patterns) recognizes the emitted `DefaultInterpolatedStringHandler` calls.
The handler constructor and append calls emit `nop`.
The next handler address load pops the formatted value.
`ToStringAndClear` emits `newString`, which allocates a `System.String` object with no modelled characters.
An explicit heap budget stops execution at `newString` because the string's size is unknown.
The handler uses the literal length and hole count to size its rented buffer.
The decoder checks both counts against the segments and bounds the sum of the literal lengths
and 32 UTF-16 code units per hole by CoreCLR's string limit, `0x3FFFFFDF`.
This also covers the handler's initial estimate of 11 code units per hole.
The largest unsigned integer takes 20 decimal digits and the largest signed magnitude takes 19.
Formatting a negative `sbyte`, `short`, `int` or `long` reads `NumberFormatInfo.CurrentInfo`.
It calls the virtual `CultureInfo.GetFormat` when the current culture is a derived `CultureInfo`.
The model assumes the current culture runs no user code there and its negative sign uses at most
13 UTF-16 code units. Unsigned integers and characters never read it.
The [`Char` implementation of `ISpanFormattable.TryFormat`](https://github.com/dotnet/runtime/blob/v11.0.0/src/libraries/System.Private.CoreLib/src/System/Char.cs) copies one UTF-16 code unit, even for an isolated surrogate.
The model uses only that this output is nonempty. It does not expose the character.
An immediate `throw new ArgumentException(message)` retains this allocation even though the fault carries only the exception type.

The runtime table also models `INumberBase<P>.CreateTruncating<Q>(Q)` for integer primitives `P` and `Q`, a static virtual slot with no body in the extracted assemblies.
`modelSite` lets the decoder take that call from the table only after an adjacent `constrained. P` prefix, where the slot binds `P`'s own member.
The same call without the prefix, or after a prefix on another type, is a hole.
The constrained-call check accepts the unlinked call only in that window, and a call of any other owner only with no prefix.

At other unlinked sites, `siteClaim` refuses a call that no model claims, and the decoder emits
a hole tagged with the raw opcode, which closed method construction refuses at a live site. An
unknown member or unsupported overload therefore cannot occur at a live site.

### Arrays, views and bulk memory

Supplied arrays carry exact element identity, length and allocation-relative backing storage.
The caller must relate that descriptor to the runtime array. Primitive integers, enums, admitted
aggregates and integer vectors share checked lifetime, initialization, bounds and authority rules.
Reference-element and multidimensional arrays, covariance and addresses of array roots are excluded.
Valid null/index failures raise their named exceptions; invalid descriptors, expired storage and
missing authority remain model faults and cannot discharge those exceptional contracts.

`newarr` allocates primitive integer/bool/char/native arrays, same-assembly integer-backed enums,
validated reference-free aggregates and supported integer vectors. The instruction carries its raw
type token, which the extraction check compares exactly, and the step reads the element's shape
from the body's checked layouts (`Method.elementShape`): a struct's stride is the size of its
checked layout, and a struct the layouts do not hold, a by-ref-like struct or `System.Object` has
no shape, so its `newarr` is unsupported. Enum payloads start at zero
even when the enum declares no zero member. Fresh non-null
identities survive frame return, including for empty arrays. Payloads start zeroed and writable.
Negative lengths and native counts above `0x7fffffff` raise `OverflowException`.
Counts from `0x7fffffc8` through `0x7fffffff` raise `OutOfMemoryException` before allocation.
For valid lengths, ordinary execution assumes global heap availability. GC and object headers
remain outside the model. [CoreCLR array allocation](https://github.com/dotnet/runtime/blob/v11.0.0/src/coreclr/vm/gchelpers.cpp)

`Array.Empty<T>()` and `ToArray` on `Span<T>` and `ReadOnlySpan<T>` bind their exact System.Runtime declarations, closed over a primitive integer, Boolean or character element.
Each allocates as `newarr` does, with the same length ceiling and the same assumption of heap availability.
The runtime returns one shared empty array per element type, for `Array.Empty<T>()` and for `ToArray` on an empty span alike. The model issues a fresh identity each time.
The [extractor](../Extractor/NativeOperands.cs) rejects identity comparisons between two value
arrays. [Null tests](OPCODES.md#reference-observations) distinguish null from a non-null array
of any length without comparing allocation identities. An empty array yields only end pointers,
whose comparison across allocations is unsupported.
`ToArray` reads the span's whole extent through `SpanView.bytes`, then copies those bytes into the fresh payload with one checked write.
The runtime allocates before it reads. A span whose bytes the model cannot read therefore faults even when its length would make the runtime throw, and no successful run returns a different array.

Array component sizes range from 1 to 65535 bytes, matching CoreCLR's
[16-bit component-size field](https://github.com/dotnet/runtime/blob/v11.0.0/src/coreclr/vm/methodtable.h).
Composite payloads have eight-byte base alignment on the admitted 64-bit targets, independent of
element stride: the [array header](https://github.com/dotnet/runtime/blob/v11.0.0/src/coreclr/vm/object.h)
preserves the [GC pointer alignment](https://github.com/dotnet/runtime/blob/v11.0.0/src/coreclr/gc/env/gcenv.base.h).
Vector arrays do not acquire 16-, 32- or 64-byte alignment from their element width. Padding bytes,
like fields, start initialized to zero. Byref-like structs cannot be array elements or fields of
heap-storable structs. The raw byref-like marker is decoded from metadata; faithful decoding and
serialization remain extractor assumptions, while the Lean layout and array checks enforce it.

Spans, slices, array conversions and `MemoryMarshal` views preserve backing identity and capability;
creating a view neither reads/initializes bytes nor grants byte authority. Readonly views permit
other authorized aliases to write. Cast lengths truncate incomplete elements and raise overflow
above Int32.MaxValue. Single-reference constructors require a live checked reference; pointer
constructors require a checked extent, not a numeric address. Raw `void*` is admitted only at exact
supported helpers/constructors. Arbitrary pointer element types and reference-bearing layouts remain
unsupported. [OPCODES](OPCODES.md) specifies the exact constructor and receiver forms.

`MemoryMarshal.GetReference` of a readonly view returns a readonly-restricted reference even
though .NET types the result `ref T`. A write through it faults instead of taking the CLR meaning,
so no proof relies on mutating storage a readonly span exposes. Element and byte offsets from a
readonly reference (CIL `add`/`sub`, `Unsafe.Add`, `Subtract`, `AddByteOffset`) take the writable
reference's allocation, bounds and lifetime checks and stay readonly, so they never regain write
permission. An empty view yields its own validated reference, never null, and any read through
it is still checked against the allocation.

Empty span getters and explicit default resets use null, zero-length views. Their element width
and write capability remain bound to the exact span type; aggregate widths and identities are
checked against the layout table. Resetting a local replaces its view without modifying backing
memory, granting authority or extending a lifetime.

`ldloca` and `ldarga` of a span local or homed span parameter push a home, a value that names
the frame's slot, and each consumer reads the slot's view when it runs, so a store to the local
after its address was taken is visible through the address, as in the CLR. A home never leaves its
frame: call, return and entry arguments are checked values, which a home is not
(`FrameAction.HomeFree`, `invokeWith_spanHome`), and admission refuses an address where a callee
takes a span by value. A readonly span reference parameter (`in` or `ref readonly`) therefore
carries the view the caller's home holds when the call runs rather than the address of that home.
Carrying the view is sound only because the home cannot change during the call: the extractor rejects `starg` and
`ldarga` of such a parameter, span `stobj`, `initobj` and `cpobj` outside the checked local
reset, `ref` and `out` span parameters, and span references in locals, returns and fields, so no
admitted code can rebind, address or overwrite a span home. The parameter's readonly attributes,
which a generic specialization copies from its definition, and these rejections are trusted
extractor decisions. Lean binds the raw argument to a managed reference and rejects its address.
A decoded span `ldobj` forwards a span value and reads a local or parameter home as the view its
slot holds when the load runs. Its preceding instruction must load or address that
exact span home, and the copy must have no incoming branch. Loads, stores and comparisons that expect a byte reference fault on a view rather than
reading it as an address.

An `in` parameter of a virtual member carries `modreq(InAttribute)` on its reference. The
modifier has no run-time effect, so the Lean signature types, parameter kinds and dispatch
metadata record the plain reference. The extractor admits only the exact `System.Runtime`
modifier on a by-reference parameter, and rejects an entry, callee or constrained slot whose
declaring type has another method with the same name and signature once the modifier is erased.
No admitted certificate therefore contains two methods that differ only in that modifier. C#
never emits such overloads.

An `init` accessor returns `System.Void modreq(IsExternalInit)`. The modifier has no run-time
effect either, so the Lean method and call metadata record a plain void return, while the
signature string keeps it. The extractor admits the modifier only directly on `System.Void`,
naming `System.Runtime.CompilerServices.IsExternalInit` from any assembly, as C# does; and the
same twin rejection covers a method equal to the accessor once the modifier is erased.

A `ref readonly` return carries the `in` parameter's modifier on a closed reference. The CLR does
not enforce it, so Lean records the plain reference return, from the method row and at each call
site, and the signature string keeps it. A store through the returned reference is legal IL with
ordinary by-reference semantics, and the model runs it as the write the CLR performs; a proof that
memory is unchanged comes from the semantics, not from the modifier.

The model of `Unsafe.As` forms a reference and preserves its address between field or vector
storage. A span, array or class reference is not the address of bytes the other type can name,
so an `As` site naming one decodes to the call hole.
Both `Unsafe.AsRef` overloads keep their call and form a reference for field or vector storage.
The closed parameter selects the byref or void-pointer overload and its exact external target.
`Unsafe.NullRef` and `Unsafe.IsNullRef` accept an indexed storage kind other than byref storage.
Their models push the null managed reference and test a managed reference for null, respectively.
Equal-size aggregate/vector `Unsafe.BitCast` uses the same snapshot representation for validated
`byte`, `int`, `uint`, `long` and `ulong` vector elements. Element signedness does not initialize
unknown bytes or change their bits. Aggregate/vector loads and stores preserve initialization masks.
Fill captures its value before writing, including aliasing cases, and preserves those masks;
Clear initializes every byte.

Whole-array and ranged `Array.Fill<T>` require the exact runtime signature and primitive or
integer-backed enum element identity. Typed array views must describe live, valid storage before
named runtime exceptions can be selected. Valid null inputs fault before range checks; other
inputs delegate to checked span slicing and filling. Range bounds use widened natural arithmetic
over the unsigned int32 arguments, retaining rejection of negative or overflowing ranges. Empty
non-null ranges perform no write. The view supplies no additional memory authority, and the shared span fill
preserves confinement and initialization guarantees. Other element families are not modeled.
Nonempty destinations need write authority, not prior readability. Copy requires initialized source
bytes. Empty operations grant no authority. Empty spans have null pinnable references; empty arrays
retain their data reference. Null array data-reference access raises its named exception.

The four Unsafe block helpers retain their calls. The closed signature selects the byte-reference
or void-pointer overload. The raw operand must match its external target and open declaration.
Each member takes a `uint` byte count and returns void. Copy takes two addresses of the same type,
and initialization takes an address and a byte. The aligned helpers require eight-byte alignment
and the unaligned helpers require one-byte alignment on every supported profile.

Block copies accept a readonly source and require a writable destination in a disjoint region.
`cpobj` permits identical addresses but rejects partial overlap.
Nonempty block accesses check lifetime, bounds, permissions, initialization, alignment and
GC-reference exclusion. Block alignment is eight unless a valid `unaligned.` prefix selects 1/2/4.
Zero-byte blocks access no memory, including through null. Prefix operands/followers and entry edges
are validated; correspondence to CoreCLR remains assumed.

The runtime table binds each endian member of `BinaryPrimitives` to its open declaration,
closed signature and external target. The retained call executes the checked span operation
for its width, byte order, signedness and try behavior.
Native integer overloads use eight-byte transfers under the validated 64-bit deployment profile.
Short ordinary operations raise `ArgumentOutOfRangeException`; short try-reads initialize the output
to zero and short try-writes preserve memory. Reads capture source before writing an aliased output.
These behaviors are runtime-helper assumptions backed by validation; they are not verified
runtime implementations.

### Static storage

The method decoder retains the storage descriptor at each static load or address. An opaque
scalar load requires the caller's binding. A reachable `stsfld` fails extraction and is refused
by the method decoder, and executing a hand-built store returns the unsupported static field
store error.

RVA storage is immutable and extraction-bound. Static keys hash full assembly/field identities;
hash injectivity is not assumed. Within one extraction, `TranslationValid` requires each identity
to name exactly one field and each field to have one identity, by the metadata row its token
resolves to (`StaticIdentitiesValid`). That row must lie in a carried, pinned slice, so a
readonly value of a pinned reference can be loaded in another assembly. Framework fields still
require their own models. Across imports, extraction/import checks reject
collisions, and composed full verification proves `linkChecked`, which compares the linked
descriptors and fails with the first `StaticCollision`. Raw `link` alone supplies no collision
guarantee.

At a live RVA field token or address, the decoder compares the operand's owner, index, type and
name with the descriptor at that instruction. It checks that the blob has the declared nonzero
size. The extractor supplies the PE bytes, class size and packing. The runtime model for
`RuntimeHelpers.CreateSpan<T>` checks the generic declaration and selects the element width
from the closed scalar type. Execution checks the storage alignment before constructing the view.

An RVA field's descriptor alignment is its packing. The extractor checks the RVA, and that its
section's virtual address and file offset agree modulo 8; the runtime premise is that CoreCLR
places the image at an 8-byte-aligned base. Its loader maps or copies images to page-aligned
memory, and the bundler pads single-file assemblies to 64 bytes or more, but a flat image the host
supplies through external assembly probing is used at the host's address, which is assumed to be
8-byte aligned and is not checked.

`StaticRegistryValid` requires unique keys, distinct allocations and live immutable storage.
`StaticWorldValid` constrains the listed descriptors. Composition requires shared keys to have equal
descriptors in one memory; it neither merges memories nor infers disjointness from different keys.
First-use absence and repeated-call world-validity are distinct caller premises.

Constructor-initialized readonly values other than the singleton slots below require named initialization assumptions.
Every readonly value requires that unmodeled code leave it unchanged.
Recognizing unconditional permitted initializer stores and faithfully decoding metadata are trusted.
All sites of a static identity must agree on the descriptor.
`StaticValuesValid` checks literal bytes or executes the recorded initializer once per field
without circular access to the values being justified. For an opaque scalar, it requires a
scalar descriptor with an empty initializer and zero placeholder bytes. Loads read the
caller's binding. An opaque array descriptor names the element of its field's primitive array type
and spans one class slot. Its binding is still live immutable static storage, so the registry
invariants are unchanged. A load reads the slot's reference through the array-field load, so a
proof holds for every array the caller binds, including one that aliases another binding.
Direct element stores outside constructors require this binding. The caller supplies the
current contents, which can differ from the constructor's values.

A [closed generic singleton getter](OPCODES.md#closed-generic-singleton-getters) reads a caller-bound reference.
The extractor checks that the nongeneric owner only constructs fresh fieldless instances and stores them in its own readonly fields.
The loaded private field receives a single `newobj` of its exact closed class, with no other store or address taking.
The module must declare no `UnsafeAccessor` method.
Each instance constructor only invokes `System.Object::.ctor()`.
The runtime must supply enough resources for initialization and preserve the stored identities.
This makes the time of initialization unobservable, so no named initialization assumption is needed.
The caller supplies the initialized slot, even when the flag is passed.

Lean checks the field operand and the closed return type, and requires one opaque reference slot with zero placeholder bytes.
The extractor remains trusted for the constructor pattern and field flags.
`staticLoad` requires a live object at offset zero whose runtime type is exactly the declared class, with no modeled bases or field storage.
Bindings for the same identity must agree on that object, and another static identity may not bind it.
Each successful read returns the existing reference without allocating or changing the binding.

A readonly field typed as a one-dimensional array of an integer, Boolean or `char` is admitted
when its static constructor stores a new array of constant length, zeroed, filled only from field
data by `RuntimeHelpers.InitializeArray` or filled by constant element stores, and does not
otherwise load the field. For fixed contents the descriptor carries the element bytes and the
constructor's
allocation and element-store instructions, with the field data `InitializeArray` copies.
`StaticValuesValid` checks the element type against the field type, reruns those instructions in
the interpreter from empty memory, and requires the array they return to hold exactly the bytes,
or the field data to be the array's size and equal the bytes. Recognizing that slice of the
constructor is trusted, as recognizing a scalar's initializer is, and the field data is the PE
image's, as for other RVA fields. A load pushes a view of the field's immutable storage, so an
element store through it faults rather than being modelled.

The runtime array is a heap object, so `readonly` protects only the reference. The extractor
checks that a computed array's elements stay those the constructor stored. The field must be
private, or internal in a single-module assembly without `InternalsVisibleTo`, so only the module
reaches it; the module declares no `[UnsafeAccessor]` method, which could reach it without a
field instruction; no method of the module takes its address; and outside the static constructor
every load reaches, in straight-line code, the array operand of `ldlen` or `ldelem` or the array
parameter of a `ReadOnlySpan<T>` conversion or constructor, so no method of the module stores an
element or lets the array escape. This covers other
types' static constructors that run during initialization. Writes through a read-only span by
`MemoryMarshal` or `Unsafe`, like reflection, are unmodeled writers the assumption above
excludes.

A `[ThreadStatic]` field is never admitted: its value is per thread, starts at its default on a
new thread and is not set by the static constructor, so the constructor's value says nothing about
it.
Profile-dependent initialization must match deployment. Reflection and other unmodeled writers are
excluded. Reports expose these assumptions; they do not establish that initialization occurred.

## Argument storage

Assigned/addressed by-value parameters have private typed homes; loads, assignment and addressing
share those homes. Byref assignment changes a private root slot; writes through it affect its
referenced allocation. Addresses of byref slots are unsupported. Owned homes expire at return and
returned references are checked after expiry. Extraction binds parameter-home indices to raw uses.

The certificate permits word64/native interchange only at metadata-bound 64-bit storage/returns.
A known i64 store into an i32/narrow home is a terminal invalid-state case and is never a
conversion or successful successor. Unknown values and mismatched homes cannot use that rule.
Null managed references are distinct from numeric zero. Access faults on null are not automatically
named throws; only explicit outcome mappings establish a named exception.

A `Memory<byte>` or `ReadOnlyMemory<byte>` entry argument is bound as the view its `Span`
gives, which assumes the caller's memory is backed by an array or is default. Over a
`MemoryManager<T>`, `Span` is a virtual call that may throw or return other storage, and the
model does not describe that caller.

## Class instances

An admitted class is non-generic, derives from `System.Object` or `System.Exception` in
`System.Runtime` directly or through admitted classes, has sequential or auto layout and no
finalizer; an abstract class is admitted as a type but never constructed. A reference to it is
`Value.object`: null, or offset 0
of a live allocation whose kind is `.object` with a runtime type (`formObject`). The runtime type
records the instance's class and its bases, nearest first, up to but excluding `System.Object`
(`RuntimeType.bases`); the class and its bases form its lineage (`RuntimeType.lineage`). Object
references carry no byte position, so code cannot
form one from an integer, a byref or an interior offset, and `ldnull` pushes the one null
object reference; `Unsafe.NullRef` keeps the distinct null byref. `ceq`, `beq` and `bne.un`
compare identities; `cgt.un` and `brtrue`/`brfalse` test presence against null only. Object
locals and parameters are roots without bytes and have no address.

`ldfld` and `stfld` of an integer, Boolean, Char or enum field of a class reach the field's
bytes in the object's allocation (`objectFieldAddress`). The model chooses the layout
independently of CoreCLR: one 8-byte slot per instance field, the fields of the furthest base
first and each class's own in declaration order after its base's (`objectFieldOffset`), so a
field keeps its offset in every derived instance. Each `ldfld` and `stfld` carries the field
reference its raw operand names, and its step resolves the slot from the field's index and type
(`Method.fieldShape`); that the raw index counts the fields of the declaring class's bases first
is metadata the extractor decodes. The model's layout needs no correspondence with CoreCLR's
layout because code cannot observe it. A [struct-typed field](#struct-typed-class-fields)
has its own allocation. For a
[selected integer field](SOUNDNESS-EVIDENCE.md#selected-integer-field-operands), the
resumable executor retains the object and field identity without exposing an address.
Ordinary execution faults as `unsupported` on `ldflda` of a scalar class field, and object
references have no integer form. Each access checks that the field's
declaring class is in the allocation's lineage, so a field of a base class is reached on every
derived instance and a field of an unrelated class on none, and a null receiver throws
`NullReferenceException`, as `ldfld` and `stfld` do; a null byref keeps its distinct
`nullDereference` fault.

`newobj` of an admitted class (`.newobj` of the constructor's `MethodRef`, under an `.object` link
in the method's table) checks the constructor's arguments, then allocates a fresh live instance
(`allocateObject`): an allocation of kind `.object` with the constructor's class and the link's
bases as its runtime type, one zeroed 8-byte slot per instance field, inherited fields included,
and authority over all of it. Ordinary execution assumes global heap availability
(`Memory.heapBudget = none`). A caller can set `some bytes` to bound cumulative allocation.
Each instance consumes its modeled size. A request exceeding the remaining budget produces
the model fault `allocationFailure`. The bound excludes collection and object headers.
The constructor then runs with the
instance as its receiver, and the instance is pushed once it returns. Lean rechecks
(`validateConstructionWith`) that the raw instruction is `newobj` of a managed site naming exactly
the instruction's constructor, that the linked method is the one the site names, that a class
constructor takes an object receiver and is linked `.object` while a value-type constructor is
linked `.aggregate`, that the link's bases are those the constructor's raw method records
(`RawMethod.objectBases`), and that the size is one slot per instance field of the constructor's
class, inherited fields included. `newobj` of an abstract class is rejected by name, as the runtime rejects it. A derived
constructor's chained call to its base's constructor is an ordinary instance `call` with the new
instance as receiver ([DerivedObject](../Examples/Proofs/DerivedObject.lean)).
The link also lists, by field index, the size of each struct-typed field, which `newobj` gives an
allocation of its own ([struct-typed class fields](#struct-typed-class-fields)).
Inside an admitted constructor, `call System.Object::.ctor()` with the exact `System.Runtime`
scope stays a call with no link, and its runtime model only consumes the receiver: the runtime's
constructor has no effect on an instance. The model entry matches that exact method reference, so
a constructor of another scope or signature has no model. No frame owns
an instance, so leaving the method that created it never expires it: an instance lives as long
as a reference can observe it, which is the reachability the collector maintains.

A class may instead derive, directly or through admitted classes, from `System.Exception` in
`System.Runtime`. Its lineage ends at CoreLib's `System.Exception`, whose 14 instance fields take
the first slots, so the class's own fields follow them. Such a lineage resolves only through
CoreLib rows. On the scalar and x64 profiles, the base call `call System.Exception::.ctor(string)` of a direct
subclass's constructor is a bound construction
([bound constructors](SOUNDNESS-EVIDENCE.md#folded-instruction-patterns)). `bindCaller?` carries
the System.Runtime facade and the rows of CoreLib's `Exception(string)` into that constructor's
body, links the base `TypeRef` to CoreLib's `System.Exception` and the call `.direct` to that
constructor's physical body. The kernel then derives the class's bases and field count from the
carried rows (`MetadataEnv.classChain`), and the CoreLib bodies initialize the inherited slots.
Any other instance method of such a class, a deeper subclass's constructor included, and a field access on
it outside that constructor carry no such rows, so the extractor refuses them by name; a base call
to another `System.Exception` constructor stays an unbound external call. `throw` of such an
instance raises `.thrownClass`.

A message built by the default interpolated string handler with integer holes can pass through
the same constructor. For example, `throw new ReaderException($"value {value} does not fit a byte")`
allocates an opaque string before constructing the exception. The fault preserves the same
class as a literal message. An explicit heap budget stops the run at `newString` because the
message size is unknown.

Memory a caller passes may record any runtime type, so `Memory.WellFormed` alone does not stop
one allocation from claiming two unrelated classes, and fields of two such classes may then
alias. A proof that needs instances of unrelated classes to be different objects states
`Memory.ClassesConsistent (declaredClasses Extracted.methodEvidence) memory` as a premise
([class catalog](../CIL/Safety/ClassCatalog.lean)): each cataloged class in an object's lineage
brings its whole base chain as the lineage's tail, which single inheritance makes true of every
CLR object. The catalog lists the class and admitted bases that each object-receiver method's
metadata records (`RawMethod.owner`, `RawMethod.objectBases`); these are metadata the extractor
decodes, and each extraction's translation certificate covers the evidence that holds them.
Under the premise, `Memory.ClassesConsistent.allocation_ne` separates objects located as
instances of two unrelated cataloged classes.

A caller states the premise once, for its entry memory, and execution keeps it ([execution classes](../CIL/Safety/ExecutionClasses.lean)).
Only `newobj` and `newarr` of a class create instances: `newobj` of its constructor's class with the bases its `.object` link states, `newarr` an array of its element type.
Frame homes, statics, value arrays and expiry create none.
The [string constructor](#created-strings) creates an instance of CoreLib's `System.String`.
A typed catch creates an instance of a [fault exception](#fault-exceptions) class.
`ObjectSitesConsistent catalog program` checks the catalog's entries for those classes and every class site of the program text and link tables against the catalog, once per extraction by `decide`.
Given it, `step_preserves_classes`, `run_preserves_classes` and `invoke_preserves_classes` keep the premise through every step, nested call, handler entry and frame exit.
Formed calls and constructions hand their continuation the same fact for the callee's final memory (`ClassesPreserved`, part of `FrameInvariants`).
Nothing is assumed about memory the program cannot produce: the entry premise stays the caller's.

References held by fields are kept apart from bytes: `Memory.slots` records, by allocation and
field offset, the object reference a field holds, and fresh storage holds null. No byte encodes
a reference, so no byte access can forge or observe one. `Memory.WellFormed` requires every
held reference to name an identity already issued, so a later allocation can never make a
dangling reference live. It also requires every frame allocation's activation label to be issued
(`frameLabels`), so a frame may allocate a home only once its activation is at most
`nextIdentity`, as frame entry guarantees. `Confined`, `MemoryBelow`, `Memory.Equivalent` and
`Memory.Renamed` each relate field references alongside bytes, the last through the allocation map.

`ldfld` and `stfld` of a field whose type is an admitted class (a `.reference` slot) locate the
field like a scalar one, so a null receiver throws
`NullReferenceException` and the owner is checked against the runtime type, then check the
field's 8-byte slot for read or write authority inside the object. A load pushes the reference
the slot holds once it forms again (`loadSlot`); a store requires the value to form, that is to
be null or a live object, and changes only that slot (`storeSlot`), so no byte and no authority
changes and every held reference stays issued. The model checks that a stored value is an
object, not that its class is the field's type: that is the verifier's typing, as for arguments,
and an object of another class read back through the field fails its next field access with
the owner check rather than reading another class's fields.

A field whose type is a class outside the model, such as `string`, an interface, a delegate or a
generic or library class, holds its reference in a slot through the same operations
([OpaqueTag](../Examples/Proofs/OpaqueTag.lean)). Its value is opaque: the reference can be
loaded, stored into another such field, compared for identity and tested against null, but no
admitted operation takes its type as a field owner, call receiver, argument, local or result, so
nothing reads through it. Its referent is an object allocation like any other, whose recorded
runtime type the model never inspects. Fields of generic parameter type or a modified type are
rejected, as are fields holding multi-dimensional arrays, whose shape a slot cannot recover from
the allocation it names.

Such a field names a generic class instance as an `apply` chain over a class head
(`TypeExpr.objectConstructor`), which binding checks against a class, interface or delegate
definition, and `object` as `System.Object` of the primitive assembly. A load of either pushes the
stack kind `opaque`, which only a store into a field of either type, `castclass`, `isinst` and a
null test take. A conditional branch can test the reference directly. Equality and inequality
accept a null literal on either side. For `cgt.un`, the null literal must be the right operand.
The reference reaches a receiver, an admitted class field or an array operation only through
a type test, which checks its runtime type.

`System.String` of `System.Runtime`, matched exactly, is the one such class that is also admitted
as the type of an argument, a local and a result ([StringValues](../Examples/Proofs/StringValues.lean),
[StringLabel](../Examples/Proofs/StringLabel.lean)). A string is an object reference on the stack
and in a root, typed `.object` with its exact scope and name, so it is passed, returned, stored in
an opaque field, compared for identity and tested against null like any object reference, and
an argument must form like one: null or a live object allocation. No string method is admitted
as a call, so nothing reads its length or characters, and a string root has no address: `ldarga`,
`ldloca` and `string&` are rejected by name, as for class instances. A modified string type is
rejected.

An instance method of an admitted class, virtual or not, is an entry whose receiver `this` is an
object reference and is not a byref. A theorem about a virtual method is about that body, which
a `call` (a base call, or a direct call into it) runs exactly. The raw method records the receiver
class and its assembly scope (`receiverClass`). Lean checks its namespace and simple name at every
nesting level against the declaring TypeDef and uses object-reference storage for `this`.
Lean rejects taking the address of the receiver or of any class-typed local or argument.

An unprefixed `callvirt` names the method in its raw operand. A direct link selects a
non-virtual method of an admitted class. Lean checks the method reference, the callee's
metadata and its object receiver, and counts the receiver among the arguments. A null
receiver throws `System.NullReferenceException` in the caller (ECMA-335 III.3.19).

An unlinked `callvirt` can select the exact external `ArrayPool<T>.Rent` or `Return` model for a supported primitive element type.
The receiver must match the runtime's shared-pool binding. See [array pool assumptions and ownership](ARRAYPOOL.md).
An unlinked `callvirt` of `List<T>.Count`, `Add`, the indexer or `Clear`, and an unlinked
`newobj` of its parameterless or capacity constructor, select their [list models](#lists).

A virtual link maps each admitted class derived from the slot's class to the body for its
instances. Lean checks the slot reference, the signature and virtual attributes of its
implementations, and the selected body for every concrete class. Execution checks the receiver
for null and reads its exact runtime class from its allocation to select the implementation.
See [virtual dispatch](SOUNDNESS-EXECUTION.md#virtual-dispatch) and
[AnimalLegs](../Examples/Proofs/AnimalLegs.lean).

`castclass` and `isinst` of an admitted class other than `System.Object` test against that
class. The operand, allocated class and base classes each retain the namespace and simple name
of every metadata row in their nesting chain. A class named `Widget` in namespace `Rows` and a
global class with the simple name `Rows.Widget` therefore give different type-test results.
In a proof, `.object scope "Rows.Widget"` names the first class. Use
`.object scope ⟨[⟨name!"", name!"Rows.Widget"⟩]⟩` for the second.
Each keeps a reference whose runtime type, its own class or one of the admitted bases
the allocation records, is the class, passes null through, and otherwise gives null (`isinst`)
or throws `System.InvalidCastException` (`castclass`) (ECMA-335 III.4.3, III.4.6). Those classes
are the instance's whole lineage below `System.Object`, so the test is exact. For an instance
the method does not construct, the runtime type, class and bases alike, is the theorem's
hypothesis, as for field access and dispatch; one it constructs records its constructor's bases.
Lean admits each only at the raw opcode of the same name and class, on an object reference, and only
against a pinned catalog class that is no interface
([DogTest](../Examples/Proofs/DogTest.lean), [DogCast](../Examples/Proofs/DogCast.lean)).

Extraction rejects by name interface, explicit-layout and finalizable classes and classes deriving from a class that is not admitted.
Generic classes are supported as [instance receivers](#closed-generic-class-receivers) and as results of [singleton getters](OPCODES.md#closed-generic-singleton-getters).
It rejects `newobj` of an abstract class, byrefs to class instances, and element addresses
and typed element accesses on arrays of class references.
Extraction admits `ldflda` on a class only for [struct-typed fields](#struct-typed-class-fields)
and [selected integer operands](SOUNDNESS-EVIDENCE.md#selected-integer-field-operands).
It rejects class fields of multi-dimensional array, generic parameter, modified or non-integer value types except for those struct-typed fields.
It rejects interface calls, virtual calls whose hierarchy the table cannot close or resolve, and type tests against interfaces, `System.Object` or classes that are not admitted.
It rejects the address of a class receiver, local or argument.

An instance of a class with no fields is an allocation of size zero: it costs no heap budget,
has no byte any access could reach, and is still distinct from every other instance, since
identity is the allocation and not an address
([TwoMarkers](../Examples/Proofs/TwoMarkers.lean)).

Object identity, runtime type and field positions are allocation metadata, which byte writes
never change, so distinct object references are distinct allocations and their fields never
share a byte; [object framing](PROOFS-CONTRACTS.md#frame-class-instances) states this for
proofs.

### Closed generic class receivers

An instance method of a closed instantiation of a generic class, such as `Codec<Wide>.Encode`, is specialized as a static method of a generic class is.
Its body is substituted at the type arguments, so a runtime type test on an argument folds and a `constrained.` call resolves for that instantiation.
The class's definition has the shape an admitted class has and derives from `System.Object` or from a non-generic admitted class.
The receiver is an object reference, as for an admitted class.
The definition's raw method records it as the generic definition applied to the definition's own parameters, numbered after the method's (`openClassReceiver`).
Metadata binding checks that class against the declaring `TypeDef` and the count of its `GenericParam` rows, and instantiation closes it at the arguments (`instantiateMethod`).
A call site must name that closed class (`calleeMatchesSite`), whose receiver takes the stack kind of an object reference (`receiverKind`), and an unprefixed `callvirt` checks it for null.

Such a receiver is a caller-supplied reference whose runtime class the method does not inspect.
The extractor rejects construction of a generic class in the extracted code, access to its fields, its virtual methods and parameters of its type.
Only [direct singleton getters](OPCODES.md#closed-generic-singleton-getters) may return one.
An instance field of its type holds an opaque reference, which no call takes as its receiver.
The extractor rejects locals of that type.
The class catalog (`declaredClasses`) lists only non-generic classes, so `Memory.ClassesConsistent` states nothing about such instances.
## Lists

The `evidence-memory` suite compares .NET and Lean results after construction, `Add`, indexer reads
and writes, `Count` and `Clear`. Cases include signed and unsigned element conversions, invalid
indices, a null receiver and invalid capacities. For failures the suite compares exception types.

`System.Collections.Generic.List<T>` from `System.Collections` has runtime models when `T` is an
integer, Boolean or Char primitive. Its members are not extracted from the runtime's bodies.
Lean runs them over a binary tree keyed by allocation identity (`Memory.collectionTable`).
`Memory.collections` observes the contents at an identity, independently of tree shape.
`CollectionState.list` pairs the element type with `ListContents`, whose keys are exactly the
indices below its length. A caller can start with `ListContents.empty` and use `ListContents.push`
to supply elements. Contracts can use `ListContents.toList` to read them in order. The indexer and
the append and replacement operations agree with list lookup, append and `List.set` on that sequence.
Each descent halves the key. Append and replacement copy only the path to the element.
Repeated writes to one instance replace the same table entry.

- `new List<T>()` and `new List<T>(capacity)` allocate an object of the closed class with no field
  bytes and record empty contents. A negative capacity throws `ArgumentOutOfRangeException`, and a
  capacity above the array length limit throws `OutOfMemoryException`. The capacity is otherwise
  not observable.
- `Count` returns the number of elements. `Add` appends one, and throws `OutOfMemoryException`
  once the list holds the array length limit. `Clear` empties the contents.
- The indexer reads or replaces the element at an index. An index that is negative, or at least
  `Count`, throws `ArgumentOutOfRangeException`, as .NET 11's indexer does.
- A null receiver throws `NullReferenceException`, as the virtual call does.

Elements are kept as numbers in the element's width, truncating an `int32` argument as `stelem`
does. On read, the indexer truncates even caller-supplied numbers to the element width before
sign- or zero-extending them to the stack width. `Count` rejects caller-supplied lengths above
the array length limit as invalid state. Allocation and renaming lemmas carry the table with
its allocation, so a proof about an instance is independent of its allocated identity.

The list instance has zero modeled payload bytes. Neither it nor the contents consume
`Memory.heapBudget`. A list's contents occupy logical offset zero in the contract footprint.
A range covering that offset allows the contents to change without granting any byte access.
The model keeps no capacity and no version. Enumeration,
`foreach`, `CollectionsMarshal.AsSpan` and other views of the storage, members other than those
above, interface calls, and reference, floating-point, enum and struct elements are rejected at
extraction.

## Struct-typed class fields

A class field typed as a non-generic, reference-free struct that is not byref-like has storage of
its own: `newobj` gives each such field, after the instance (`allocateStructFields`), a fresh live
heap allocation exactly as long as the struct's checked layout, zeroed, with authority over all
of it and its end as a sentinel, charged to any heap budget like the instance. The field's slot
holds the origin of that allocation, as a [value-array field](#value-array-fields) holds its
array's. `ldfld` copies the struct's bytes out of the allocation and `stfld` overwrites them, as
for a struct field reached through a reference. `ldflda` gives a writable reference to offset 0
of the allocation, so reading or writing through it, a span over it or `Unsafe.Add` from it are
bounded by the field: past the struct's last byte faults on the field's own allocation rather
than reaching the instance's next field. Since the address names the field's allocation and not
the instance's, `Unsafe.ByteOffset` between fields never exposes the model's field offsets.

Each access checks that the slot holds offset 0 of a live heap allocation whose size is the
struct's (`fieldStorage`). A null slot is a field the constructor gave no storage and is
`unsupported`; anything else is an ill-typed state. Lean
resolves the field's struct and its size from the method's checked layout environment
(`LayoutEnvironment.classSlot`). Only a struct field receives an ordinary managed reference
from `ldflda` on a class owner. A class constructor's definition lists
each such field by model index and struct (`RawMethod.objectStructFields`), and Lean resolves the
signature of every instance field of the class and its bases and requires the list to be exactly
the fields holding a struct of the class's own assembly whose non-generic layout the extraction
declares, each named by that struct (`ClassLayouts.structFieldsMatch`). The constructor check
indexes the declarations in that assembly once, keeping namespace and name columns separate.
The supplied field list cannot influence this index. Decoding the constructor checks
each listed size against the struct's computed layout, and the `.object` link of every
construction must carry exactly the constructor's indices and sizes (`validateConstructionWith`).
A struct field of another assembly, or one without a declared layout, gets no storage, so any
access to it is `unsupported`. For a caller-supplied instance, each struct-typed field is assumed
to hold the origin of a separate allocation of the struct's size whose bytes represent that field.
The model does not enforce distinctness across slots. Proofs that rely on it must state it as a
precondition, including for fields on distinct instances.

The extractor admits these fields in [ClassStructFields](../Examples/Assembly/ClassStructFields.cs).
Generic structs, structs from imported layouts and inline arrays are not admitted as class fields.

## Arrays of class references

An array of a class `E` is itself a class instance: `.newarr E` allocates, through
`allocateObject`, an allocation of kind `.object` whose runtime type is `E[]`
(`referenceArrayType`) with no bases, one 8-byte slot per element and nothing else, so its
length is its size over the slot width. Its elements are references held in
`Memory.slots`, as class-typed fields are, and fresh elements are null. With an explicit heap budget, the array consumes eight bytes per element.
This accounting excludes the CoreCLR header and length word. A short budget produces
`allocationFailure`. The length decodes as
`newarr` decodes it for value arrays: negative lengths and native counts above `0x7fffffff` raise
`OverflowException`. A count from `0x7fffffc8` through `0x7fffffff` raises
`OutOfMemoryException` before the budget check.

`ldlen`, `ldelem.ref` and `stelem.ref` on such an array (the object arms of `elementInstruction`)
locate it with `referenceArrayOf`: a null array
throws `NullReferenceException`, and a reference to anything but offset 0 of a live array of
class references is an ill-typed state. An index read unsigned at or past the length then
throws `IndexOutOfRangeException` (`referenceArraySlot`), so a negative int32 index is out of
range, as in CoreCLR. A load pushes what the element's slot holds through `loadSlot`, as a
class-typed field load does. A store first checks covariance (`storableIn`): null is always
storable, and an instance of a class, admitted or opaque, is storable exactly when the array's
element class is in its lineage, which records every base up to `System.Object`, so a `Square`
stored into a `Shape[]` that is really a `Circle[]` throws `ArrayTypeMismatchException`. The
covariance check is the CLR's rule only because the array's element type is a class: an instance
is never assignable to a class outside its base chain, while an interface element would also
admit the instances implementing it, which the lineage does not record. Any other stored value,
such as an array, is unsupported rather than an exception: the model does not record the
interfaces or array covariance the CLR would consult for it. The store itself is
`storeSlot`, so it changes only that slot. The checks run in CoreCLR's order: null array,
index, then type.

## Value-array fields

A class field typed as an array of a value element `E` (an `.array` slot) holds
the array's reference in the object's slot for that field, as a class-typed field does; the
array's bytes stay in their own allocation. The field is located like any other, so a null
receiver throws `NullReferenceException`, and the slot needs read or write authority. A store
(`storeArraySlot`) keeps null for the null array, and otherwise the array's origin, which must
be offset 0 of a live heap allocation exactly `length * width E` bytes long, with element type
`E`; anything else, such as a slice, a caller buffer or an array of another element, is an
ill-typed state. A load (`loadArraySlot`) rebuilds the array from the slot: null gives the null
array, and an origin gives the whole allocation as an array of `E`, its length the allocation's
size over the element width, validated like any array before it is pushed. A load of what a
store kept therefore returns the stored array exactly. The caller assumes the same of memory it
supplies: a value-array field slot holding a reference at entry names offset 0 of a heap
allocation that is the whole runtime array of the field's element type, the relation to the
runtime array a supplied array argument already requires. The allocation records no element type,
so the field's declared element is what the load trusts.

The extractor emits these operations for a field typed as a single-dimensional array of an
integer, Boolean, char, integer-backed enum, reference-free struct or integer vector, and Lean
rechecks the emitted element against the raw field token, and a stored value against an array of
that element on the evaluation stack. A vector's type fixes its width. For an array of structs,
`Method.fieldShape` resolves the field through the method's checked layout environment and reads
the element size from the struct's computed layout. See [TilePairs](../Examples/Proofs/TilePairs.lean).

The extractor admits a single-dimensional array of an admitted class or of `string` as a
parameter, local, return or `newarr` type, typed as an object on the evaluation stack. An array of
such a static type holds elements of a class derived from it at run time, so its element type is
a class, as the covariance check needs. Lean binds a type named as an object, outside the type a
class instance field holds, only to a class of a pinned assembly or to `string`
(`objectNamed`), so no signature, local, type operand or generic argument names an array of an
interface, of `object` or of another class outside the pins, any of which may type an interface
array. An element of a `string` array is an opaque reference, which is loaded, stored, compared
and tested for null but never read through. The extractor names the
element class as an object in the raw array type and the `newarr` token, and Lean requires each
`newarr` to carry that token and rechecks `ldlen`, `ldelem.ref` and `stelem.ref` against their raw
opcode and operand kinds. An
element address (`ldelema`) or a typed `ldelem`/`stelem` on such an array is rejected by name,
since a byref to a reference slot is outside the model, as is the address of an argument or
local holding such an array. A class field typed as such an array holds the array's reference
in its slot and is read and written as a class-typed field is, the raw field type rechecked as
an array of a class. Multi-dimensional arrays, arrays of interfaces, `object`, classes outside
the model other than `string`, generic instantiations or value types other than the admitted
value arrays are rejected.

## String literals

`ldstr` pushes the object `Memory.literals` binds to its text; the model never allocates one
([StringLiterals](../Examples/Proofs/StringLiterals.lean),
[StringDefault](../Examples/Proofs/StringDefault.lean)). Execution never changes the bindings
(`invoke_literals`),
so within a run one text always loads one object, and two loads of it are identical. ECMA-335
III.4.16 gives this guarantee. Roslyn marks assemblies
`CompilationRelaxations(NoStringInterning)`, which lets a runtime drop that guarantee, so the
claim rests on CoreCLR: in .NET 11,
`StringLiteralMap::GetStringLiteral` (`src/coreclr/vm/stringliteralmap.cpp`) resolves every
literal through the one `SystemDomain::GetGlobalStringLiteralMap()`, collectible modules
included, and never consults the relaxation.

The model claims nothing further. Distinct texts may bind one object, and a literal may be the
same object as a caller's string, as interning that string at run time makes it. The bound object
must form as a live object; an unbound text stops as unsupported rather than loading null, since a literal is
never null. A literal is an opaque string like any other, so nothing reads its length or
characters. Each bound literal must name an issued identity (`Memory.LiteralsBounded`) for a
contract to transfer across [allocation renaming](PROOFS-BINDING.md), since a literal names the
caller's object and not one the method allocates. The extractor accepts well-formed UTF-16, including surrogate pairs and control characters.
An unpaired UTF-16 surrogate has no corresponding Unicode scalar and is rejected.

A load of System.Runtime's `string.Empty` decodes to `ldstr ""` ([StringEmpty](../Examples/Proofs/StringEmpty.lean)).
CoreCLR stores the interned empty literal in that field: in .NET 11, `StringObject::InitEmptyStringRefPtr` (`src/coreclr/vm/object.cpp`) takes it from the same global literal map that `ldstr` reads, the runtime's startup (`src/coreclr/vm/appdomain.cpp`) stores that reference in `string.Empty`, and the JIT reads the field as the empty literal (`CORINFO_FIELD_INTRINSIC_EMPTY_STRING`, `src/coreclr/vm/jitinterface.cpp`).
The extractor admits only the exact `static readonly` System.Runtime field.
Lean requires the operand to name exactly that field, its owner's platform definition to be a class and the site to carry no static field evidence, and refuses any other access to the field.
The literal image interns `""` for every method that loads `string.Empty` or calls the string constructor below (`LiteralImage.operands`).

## Created strings

The `primitive` suite compares `string.Empty`, `new string(char, int)` and `string.Create` on .NET
with their checked executions in Lean. Zero counts must return the same object as `string.Empty`,
and negative counts must throw `ArgumentOutOfRangeException`. For positive counts the suite
encodes the host string's length and UTF-16 code units in the model's layout and checks the full
initialized allocation, including its terminator and padding. The callback cases include
`U+0000`, `U+6F22` and an unpaired high surrogate. The test reads no CLR object headers.

`new string(char c, int count)` of System.Runtime runs the `stringFill` runtime model, which follows .NET 11's `String.Ctor(char, int)` ([StringFill](../Examples/Proofs/StringFill.lean)).
A negative count throws `System.ArgumentOutOfRangeException`, and a zero count returns `string.Empty`, which the model loads as `ldstr ""` does.
Any other count allocates through `FastAllocateString`, which throws `System.OutOfMemoryException` above `CORINFO_String_MaxLength`, 0x3FFFFFDF code units (`AllocateString` in `src/coreclr/vm/gchelpers.cpp`), and the model then fills the string with the low 16 bits of `c`.
The model checks the operands in that order, as the runtime does.
A created string is an instance of CoreLib's `System.String`, charged to `Memory.heapBudget` like any instance (`allocateString`), and holds the bytes a loaded literal holds: its length, two bytes per UTF-16 code unit, a two-byte terminator and four bytes of padding.
The first code unit is 4 modulo 8, as on 64-bit .NET 11, so an eight-byte aligned access there faults (`stringCharacterOffset`).
That layout is the model's, not the runtime's object layout, so code may access only the code units (`allocateString_permitted`).
An object reference carries no byte position, and the only reference into a created string is the span that `string.Create` gives its callback.
A read or write through `Unsafe` just before or just after that span faults, since .NET 11 keeps the string's length and terminator there.
Running out of budget is the model's `allocationFailure`, which is not a CLR exception.

`string.Create(int length, TState state, SpanAction<char, TState> action)` of System.Runtime, under `call` without `tail.`, runs as .NET 11's `string.Create` ([StringCreate](../Examples/Proofs/StringCreate.lean)).
A negative length throws `System.ArgumentOutOfRangeException`, and a zero length returns `string.Empty` without invoking the action.
Any other length allocates the string as the constructor above does, with every code unit zero, as `FastAllocateString` leaves it.
The action is then invoked with a writable `Span<char>` over exactly the string's code units and the state, and the call returns the string.
The span is an argument of the callback's frame and nothing it can reach outlives the callback, since a `Span<char>` is a ref struct, so the string's code units are unchanged once the call returns.
The runtime checks for a null action before the length, but every admitted action is a delegate the method has just created or loaded, so the model has no null case.

The action must be the compiler's cached delegate of a static lambda, which the decoder folds ([cached delegates](#cached-delegates)).
The call's link is a catalog that names the lambda's body, and the step enters it, as `calli` enters a catalog target.
The lambda is an instance method of the compiler's `<>c` class whose body never loads, addresses or stores its receiver (`receiverUnused`), so the model passes a null receiver in place of the singleton `<>c` instance the delegate closes over.
Lean checks the receiver rule on the body's own instructions.
The model rejects every other `String` constructor and member.

### Cached delegates

C# compiles a static lambda passed as a delegate into a lazily cached delegate of an instance method of a nested `<>c` class:

```text
ldsfld   <>9__N_0          // the cache
dup
brtrue.s MERGE
pop
ldsfld   <>9               // the singleton
ldftn    <M>b__N_0
newobj   SpanAction`2::.ctor(object, native int)
dup
stsfld   <>9__N_0
MERGE:
call     String::Create<TState>(int, !!0, SpanAction<char, !!0>)
```

The decoder folds the window into the `ldftn` alone, whose method pointer is the action `string.Create` consumes (`delegateCacheFold`).
Lean checks the window's shape: the store names the cache the window loads, both static fields belong to the lambda's declaring class, the branch lands on the call, the constructor is the delegate's `(object, native int)` constructor, the delegate is the call's last parameter, and no branch or handler enters the window.
The fold is equivalent to the runtime's run when both delegates the window can pass invoke the same method with an equivalent receiver, which needs two facts about the whole module that the extractor checks and Lean trusts (`DelegateCaches`).
Every load and store of the cache in the module is a window of the same lambda and singleton, so the cache holds null or such a delegate.
The search resolves only references that name a static field of a private compiler-generated nested class, so other code in the module may use fields of unpinned assemblies.
A reference through an unpinned assembly to a field with such a name is refused, since that assembly could forward it to the cache.
The singleton is a `static readonly` field of the lambda's class that only that class's static constructor stores, and that constructor is [unobservable](SOUNDNESS-SPEC.md), so the delegate's receiver is a field-less `<>c` instance that the lambda never reads.
The extractor requires a private compiler-generated nested class, shared fields and no `UnsafeAccessor` methods in the module.
The cache and the singleton must each have a field name of their own on that class, since the search finds a field by its name and its type's full name, not by the type's assembly.
As with readonly storage, the model excludes writes from outside the module through reflection or other unmodeled access.
Allocating the delegate and the singleton is not charged to `Memory.heapBudget`, since neither object is observable.
For a generic lambda class, the cache load, singleton load, target and cache store must all name the same instantiation.
The singleton's type must be that class and the target method itself must have no generic parameters.
The constructor and the call must agree on the closed state type, including the layout of a generic struct used as state.
The decoder checks every use of each such field token before folding it.
No storage is shared between instantiations and no ordinary access to a generic static is admitted by this rule.

## Fault exceptions

CoreCLR makes the exception itself when an instruction overflows, divides by zero or accesses
memory through a null managed pointer. [`FaultException`](../CIL/Safety/HeapObjects.lean) names
these three exceptions with the CoreLib classes they derive from. The
[checked interpreter](../CIL/Safety/Execution.lean) assumes that CoreCLR raises
`System.OverflowException` for `.arithmetic .overflow`, `System.DivideByZeroException` for
`.arithmetic .divideByZero` and `System.NullReferenceException` for the
[listed accesses](OPCODES.md#accesses-through-a-null-reference) when their address is null.

A `nullDereference` fault alone does not show that CoreCLR raises an exception, because the model
also faults where CoreCLR only computes an address. [`accessesNull`](../CIL/Safety/NullAccess.lean)
therefore decides by the operation and its address operands. `step_raises_null_iff` in
[NullAccessLemmas](../CIL/Safety/NullAccessLemmas.lean) proves that a listed operation which
completes with some pointer as an address reaches the exception with another address in its place
exactly when that address is null. CoreCLR must raise the exception at each listed access, and the
`FaultHandlers` comparison [runs accesses of each family](VALIDATION-COVERAGE.md#execution-and-extraction-regressions) in .NET.

A catch tests the class by name. `System.Runtime` and CoreLib name the same exception classes, and
a class of the same name in another assembly makes the outcome unsupported. The catch then
receives a fresh object (`allocateFaultException`) with one slot for each of the fourteen instance
fields of `System.Exception`, charged to the heap budget. The runtime chooses the contents of
those fields, so the model records none and grants no access to them. A proof cannot read the
message, the `HResult` or the stack trace.

### Faults in optimized code

Outside the cases below, the listed accesses raise the exception in unoptimized and in optimized
.NET 11 code for any field offset, also when nothing uses the value or the address. The JIT tests
the object address of a field access
([`fgMorphExpandInstanceField`](https://github.com/dotnet/runtime/blob/v11.0.0/src/coreclr/jit/morph.cpp#L3742)).
It leaves the test to the access itself only when the field is near enough to address zero for the
access to fault
([`fgMarkAddrModeForFieldAddr`](https://github.com/dotnet/runtime/blob/v11.0.0/src/coreclr/jit/morph.cpp#L3609)).

Optimized .NET 11 code is known to depart from the CIL in three cases, and LeanCIL covers only the
first:

- It drops an `X86Base.X64.DivRem` whose result nothing uses, because the JIT records no exception
  for a hardware intrinsic other than a memory access or a vector division
  ([`OperExceptions`](https://github.com/dotnet/runtime/blob/v11.0.0/src/coreclr/jit/gentree.cpp#L8828-L8860)).
  It can also move the division out of a protected range. The divide error is therefore an
  `unsupported` fault, `hardwareDivideError`, which no catch takes and no proof can name.
- It can lose the null test of a read when the value read, or an expression that contains the read,
  is subtracted from a constant such as minus one or the largest value of the type, as in
  `-1 - value` for a `ref long value`. The JIT turns the subtraction into an exclusive or and
  processes the operand twice
  ([`fgOptimizeAddition`](https://github.com/dotnet/runtime/blob/v11.0.0/src/coreclr/jit/morph.cpp#L10640-L10668)),
  and the second time it takes the address as tested
  ([`optNonNullAssertionProp_Ind`](https://github.com/dotnet/runtime/blob/v11.0.0/src/coreclr/jit/assertionprop.cpp#L5352-L5372)).
  A read whose result nothing uses then disappears and the method continues. Otherwise the JIT can
  remove the handler, so the exception leaves a protected range that catches it.
- It can move a faulting operation with the same operands in every iteration to the front of its
  loop, past assignments to local variables
  ([`optimizer.cpp`](https://github.com/dotnet/runtime/blob/v11.0.0/src/coreclr/jit/optimizer.cpp#L4842-L4864)).
  A handler then reads those locals as they were before the loop. The operation can also pass an
  earlier one that faults, and the handler of the later fault runs. This happens in a loop whose
  variables fill the registers, where the JIT moves a division but leaves a cheap read in place
  ([`optIsProfitableToHoistTree`](https://github.com/dotnet/runtime/blob/v11.0.0/src/coreclr/jit/optimizer.cpp#L4055)).

The model follows the CIL in the last two cases, so a theorem about such a method can be false of
its optimized code. No check reports them.

## Argument guards

`ArgumentNullException.ThrowIfNull(object, string)` and the integer instances of
`ArgumentOutOfRangeException`'s `ThrowIfZero`, `ThrowIfNegative`, `ThrowIfNegativeOrZero`,
`ThrowIfEqual`, `ThrowIfNotEqual`, `ThrowIfGreaterThan`, `ThrowIfGreaterThanOrEqual`,
`ThrowIfLessThan` and `ThrowIfLessThanOrEqual` run as checked operations
([CIL/ArgumentGuards.lean](../CIL/ArgumentGuards.lean)). Each ends in the named outcome
`.thrown .argumentNull` or `.thrown .argumentOutOfRange` exactly
when its condition holds, and otherwise pops its operands and leaves memory unchanged
([GuardCount](../Examples/Proofs/GuardCount.lean), [GuardIndex](../Examples/Proofs/GuardIndex.lean),
[GuardRequired](../Examples/Proofs/GuardRequired.lean)). The contracts follow the .NET 11 sources:

- `src/libraries/System.Private.CoreLib/src/System/ArgumentNullException.cs`: `ThrowIfNull` throws
  `new ArgumentNullException(paramName)` when `argument is null` and returns otherwise.
- `src/libraries/System.Private.CoreLib/src/System/ArgumentOutOfRangeException.cs`: `ThrowIfZero`,
  `ThrowIfNegative` and `ThrowIfNegativeOrZero` test `T.IsZero` and `T.IsNegative`
  (`INumberBase<T>`); `ThrowIfEqual` and `ThrowIfNotEqual` use
  `EqualityComparer<T>.Default.Equals`; the four ordering guards compare `value.CompareTo(other)`
  with zero (`IComparable<T>`). Every throw goes through a `[DoesNotReturn]` helper that throws a
  new `ArgumentOutOfRangeException`.

On `sbyte`, `byte`, `short`, `ushort`, `int`, `uint`, `long`, `ulong`, `nint` and `nuint` these
members are the mathematical tests on the integer the type denotes, which is what
`ZeroGuard.throws` and `ComparisonGuard.throws` state over `guardOperand`: a narrow value takes
the low bits of its `int32` stack slot, unsigned values are never negative, and the native
integers take the 64-bit target. Only the exception type is claimed. Its message, `ParamName` and
`ActualValue` are not modeled, and the outcome allocates nothing, as with any `.thrown` outcome.
The `paramName` argument, a compiler-supplied literal, is popped unread, so a proof binds that
literal like any other.

Each guard keeps its call. The runtime model binds the open declaration and the exact external
target before selecting the checked memory operation at the closed type and signedness. Other
instantiations, among them `char`, floating-point and `decimal`, the `void*` overload of
`ThrowIfNull`, and the string guards such as `ThrowIfNullOrEmpty`, which read characters, are
rejected calls. `ThrowIfNull` on a value array or any other operand that is not a class instance or
null is rejected by name, since the model tests only object references.

## Primitive comparison

`CompareTo(T)` on `sbyte`, `byte`, `short`, `ushort`, `int`, `uint`, `long` and `ulong` runs as a
checked operation ([CIL/PrimitiveCompare.lean](../CIL/PrimitiveCompare.lean)). The receiver is a
reference to the value, as the compiler passes it, and is read with the checks of `ldind`; the
argument is read as `guardOperand` reads a guard's. The result is `compareToResult`, after the .NET
11 sources in `src/libraries/System.Private.CoreLib/src/System/`: `Byte.cs`, `SByte.cs`,
`Int16.cs` and `UInt16.cs` return `m_value - value`, which always fits an `int`, and `Int32.cs`,
`UInt32.cs`, `Int64.cs` and `UInt64.cs` return -1, 0 or 1. Memory is unchanged.
`Tests/PrimitiveCompare.cs` compares every modelled type with .NET on boundary values, including a
call that passes the addresses of its arguments as `in` parameters.

The runtime model binds the open declaration and the exact external target of each owner.
`CompareTo(object)`, which unboxes, and the `CompareTo` of `char`, `nint`, `nuint` and the
floating-point types are rejected calls.

## Nullable integers

`Nullable<T>` over `bool`, `sbyte`, `byte`, `short`, `ushort`, `int`, `uint`, `long` or `ulong` is
an aggregate. CoreLib declares it sequential with `bool hasValue` then `T value`, so the value sits
at the width of `T` and the struct is twice that width; the extractor checks the resolved
definition's two fields, its layout kind and its missing packing and size before it states that
layout. The field placement rests on that check and on the correspondence to CoreCLR assumed for
every layout.

`get_HasValue`, `get_Value`, `GetValueOrDefault()`, `GetValueOrDefault(T)` and the constructor run
as `MemoryOp.nullable` ([CIL/Nullable.lean](../CIL/Nullable.lean)), after the .NET 11
`src/libraries/System.Private.CoreLib/src/System/Nullable.cs`:

- the reads take the receiver by reference, as the compiler passes it, with the checks of `ldind`;
- `get_Value` throws `InvalidOperationException` when the `hasValue` byte is zero, and
  `GetValueOrDefault(T)` returns its argument then;
- `GetValueOrDefault()` returns the value field whatever `hasValue` holds;
- `call .ctor(T)` writes `hasValue` and the value in one checked snapshot write that keeps the
  padding between them as it was, initialized or not, so a local of a body without `InitLocals`
  constructs as CoreCLR's two field writes do;
- `newobj .ctor(T)` pushes the struct with zero padding, as a zeroed temporary would hold.

`Tests/Nullables.cs` compares each member with .NET, including the exception from an empty
`Value` and a nullable field of a struct. A native-integer element and a member without a model,
such as `Equals` or `op_Implicit`, are rejected calls.

## Sequential struct layout

Admitted layouts are reference-free and bounded by 65,536 bytes. Sequential fields include supported
integers/enums, nested aggregates and admitted vectors. Closed same-assembly generic owners bind
their original fields, arguments and constraints to substituted layouts. A generic layout's owner
is a struct's generic definition, and a class application never closes to a layout entry. Field
order, packing, size and target architecture determine offsets. Unset packing is a limit of 64 bytes; nested alignment
comes from the child layout, capped by packing. Inferred sizes include tail padding, declared size cannot
truncate fields, and empty structs occupy at least one byte. Explicit overlap follows byte storage.

An `[InlineArray(n)]` struct has one instance field, sequential layout and no declared size; CoreCLR
sizes it as `n` times that field. The extraction states `n` as the row's `inlineLength`, and
`computeLayout` derives the size from it and the field's own width, so `LayoutsValid` rejects an
extracted size that disagrees with either. Its elements are
reached through the compiler's `InlineArrayElementRef` and `InlineArrayAsSpan` helpers, which are
ordinary extracted methods over `Unsafe.As`, `Unsafe.Add` and `MemoryMarshal.CreateSpan`. The
layout audit reads the count for a supported scalar inline array from its defining image.
It requires the runtime constructor with one `int` parameter, a prolog of 1, a positive
little-endian signed length and zero named arguments. A second instance field, an explicit
layout, a declared size or a duplicate inline attribute is rejected.
An inline array of more than one span, or of a struct holding one, is rejected as well: a layout row describes the single field, so it cannot place the spans of later elements.

Open or class generic owners, explicit/auto generic layouts, reference/float fields
and recursive/depth-over-128 layouts are rejected. Vector512 fields are excluded because their aggregate
alignment is not modeled. Storage is managed layout and is not interop marshalling.
Correspondence to
[CoreCLR layout](https://github.com/dotnet/runtime/blob/v11.0.0/src/coreclr/vm/classlayoutinfo.cpp)
is assumed; runtime probes and kernel layout bounds supply different kinds of evidence.

## Span fields in ref structs

A byref-like struct may declare `Span<T>` and `ReadOnlySpan<T>` fields, and its local is a `.structWithSpans` home.
Each span field reserves 16 bytes of the home at the offset sequential layout gives it: the field's slot holds the view's backing reference and its last bytes hold the length.
CoreCLR 11 keeps declaration order for these structs, `Pack` included, so field offsets and the struct's size are the runtime's; the `layout` suite compares the extracted offsets, size and span slots of such structs, unpacked and under `Pack` 1 and 4, with the runtime's on x64.
Byte access to a reserved field faults, so only `stfld`, `ldfld` and `ldflda` reach it, and a span operation given the field's address reads the view the field holds.
The home records each span field's element width and access when it is created, and a span operation reads the field's view at that width.
`ldflda` therefore faults unless the home's record matches the field's declared type: a struct reinterpreted through `Unsafe.As` as one whose span field has another element type, another access or another offset cannot hand a span operation a view of the wrong width.
`Slice`, whose element offsets depend on the width, also faults unless the receiver's view has the element width and access of the call's span type, so IL that passes a struct home or a span local of another span type as the receiver cannot shift the slice.
`stfld` checks the field's storage, element width and access, and the view's lifetime: a frame buffer may be assigned only if its frame's label is at most the label of the frame that owns the struct home, so the buffer's frame is the home's own or one that outlives it.
A callee's `stackalloc` buffer therefore cannot be stored in its caller's struct; the C# compiler refuses this through ref safety, and the model refuses it at the store.
The refusal relies on `Memory.WellFormed.frameLabels`: every home of well-formed caller memory carries a label below `nextIdentity`, the activation the callee receives. From memory holding a home labelled with that activation, the store succeeds and the field outlives its buffer.
`ldfld` and span operations revalidate the view, so a view whose storage has expired faults where it is read.
`storeSpanField_load` proves that loading a field after a successful assignment returns the assigned view, length included.

The extractor admits span fields of a byref-like struct with sequential layout that is not nested in another struct; their elements are primitives, enums or integer vectors, and a generic owner's must be primitive.
Lean gives a span of structs no field type, so the extractor refuses such a field at admission.
A struct with exactly one span field can move by value through `ldloc`, `stloc`, `ldobj`, `newobj`, parameters and returns.
The value carries snapshots of the ordinary bytes before and after the field separately from its view.
A load checks read access to both ranges and revalidates the view.
Each snapshot preserves the bits and initialization flag of every byte, including padding.
The holder can move after a constructor assigns just its declared fields. Reading an uninitialized byte as data still faults.
A store checks both byte counts, the field's width and access, and the permissions and lifetime required by `stfld`.
Each copy has its own position and field while retaining the same backing buffer and view bounds.
An entry or managed callee that takes the parameter's address or assigns to it receives a private home.
Lean checks the home's size and its single reserved field's offset, element width and access against the computed layout.
Entry stores the incoming `.holder` with the same checks as a local copy and rejects ordinary aggregate bytes.
An argument only loaded by `ldarg` has no home. Its caller supplies the declared shape and the load revalidates the backing storage.
Replacing the callee's field leaves the caller's field unchanged, while writes through a writable span affect the shared buffer.
An `in` argument naming the field keeps its address across the call, so another argument that writes the field changes subsequent reads through the first.
A `.holder` constructor link must match the checked size, field offset, element width and access. Its caller-owned temporary starts zeroed with an empty span and the same slot protection as a local.

`ldfld` reads a field through the holder's address.
The extractor refuses it on a holder value, as in `ldarg.0; ldfld` of a by-value parameter, because the model reads no field out of a `.holder` value.
Multiple span fields still require address-only access.
The extractor refuses `stobj`, `initobj`, `cpobj`, `Unsafe` and `MemoryMarshal` byte transfers of structs with span fields.
`RuntimeHelpers.IsReferenceOrContainsReferences` of such a struct is refused, since the runtime answers `true` for it.
Allocation renaming keeps both runs' assignment checks equal, since well-formed memory carries only issued frame labels; see [allocation renaming](PROOFS-BINDING.md).

## Value tuples

Only the exact supported `System.ValueTuple<T1,T2>` and `System.ValueTuple<T1,T2,T3>` identities
whose items are primitive integers of one width are admitted, with item `i` at offset `i * width`.
Their instance size is CoreCLR's auto-layout size: the items' extent rounded up to 4 bytes when
it is 3 or 4, and to a multiple of 8 above that, so `(byte, byte, byte)` is 4 bytes. CoreCLR auto layout can reorder items of different widths; those tuples, other arities,
enums, nested aggregate items and other tuple methods are excluded. A tuple field in a struct
aligns to its instance size capped at eight bytes. `newobj` of the
item-wise constructor `.ctor(!0, ..., !n)` of an admitted pair or triple whose items all have one
type, `sbyte`, `byte`, `short`, `ushort`, `int`, `uint`, `long`, `ulong`, `nint` or `nuint`, pushes the tuple holding its
arguments, each truncated to the item width, then zeroed padding; an in-place `call` of the constructor is not admitted.
Lean checks the equal-width auto-layout restriction and the constructed layout.
`runtimeModel_aggregate_size` proves that every aggregate constructor in the runtime table
produces a model whose byte count equals the size at the owner's layout index.
Faithful resolution and runtime ordering remain assumptions.

## Typed copies

`cpobj_writes_snapshot` proves destination bytes equal the source snapshot and are initialized,
including padding. Access and initialization premises remain mandatory. References have provenance
and offsets, not nominal CLR type tags: relating `cpobj` to the runtime additionally assumes both
storage regions are compatible with its validated type token. Runtime tests are not a JIT proof.

## Struct instance calls

Admitted direct instance calls use a managed-reference `this`; by-value arguments have private homes.
Existing-storage constructors use the receiver's storage and retain its initialization checks.
An unlinked `newobj` for either span type resolves its constructor by opcode, closed signature
and open declaration. The model consumes the array and optional bounds, pointer and length, or
single reference and pushes the checked view. Array views require admissible array storage. The
owner determines write capability and the element layout determines stride. An absent model faults
with `unlinkedCall` after the operand observation check. Aggregate `newobj` uses zeroed
caller-owned temporary storage, a void constructor and checked snapshot readback.
Padding/layout correspondence and resource availability remain assumptions.

Tail transfers retire the caller frame before checking callee arguments, so references into retired
storage fail even if unused. Typed `ldftn`/`calli` identities carry exact closed signatures and
certificate-bound targets; integers cannot fabricate them. Tail cycles need termination proofs.
Only the admitted default-managed static signature subset is supported; imported/intrinsic tail
calls, unmanaged conventions, null table entries and mutable tables are excluded.

Immutable native handler tables require a faithful explicit runtime-slot binding, live static
storage, aligned initialized readable bytes and an exact catalog signature. Targets are supplied
identities and are not decoded addresses. The reachable `calli` sites must agree on one signature
for native table storage. The same feature-flow mask determines the frame storage and scalar
stack checks. Only a live local load immediately before a live `calli` (optionally separated by
`tail.`) marks a native integer local as a method pointer. A dead call leaves native integers
and native pointer parameters in their ordinary storage. Table-pointer handler signatures
and arbitrary mutable raw-pointer dispatch are excluded.

## Integer enums

Same-assembly non-generic enums execute with their validated integer storage. Signatures and
array elements retain the defining assembly and the namespace and simple name of each declaring row.
Two declarations can therefore have the same printed name and select different overloads.
All underlying bit patterns are admitted, including those without a named constant. Narrow
extension/truncation follows the underlying type. Boxing, reflection, enum instance methods and
external enum dependencies are excluded; equal byte widths do not authorize replacing one enum
identity with another.

Checked pointer parameters and locals admit these enum types and `char`, using the existing
allocation-relative reference representation and integer loads/stores. Enum pointees retain their
validated declaration identity and underlying storage; character pointees require the exact runtime
type identity. This admission does not extend to floating-point, nested-pointer or
reference-bearing pointees.

## Portable bit helpers

Rotations use modulo-width counts; counts/reversal and log2 follow the scalar bit-vector model.
Log2(0) is zero. Round-up returns zero for zero/overflow; signed power-of-two tests exclude the sign
bit. Native overloads assume 64 bits. Primitive signed and unsigned 32-bit, 64-bit and native
`RotateLeft`/`RotateRight` overloads share the same bit-vector rotation model. Primitive integer
population/leading-zero/trailing-zero counts reuse the same count functions, with the result
encoded in the declared 32-bit or 64-bit stack representation. Unsigned primitive `Log2` uses
the same logarithm function and result encoding. Primitive `IsPow2` uses the signedness-aware
power-of-two model. Signed `Log2` is unsupported. The signed `BitOperations.TrailingZeroCount`
overloads count the operand's two's-complement bits, as the runtime casts to the unsigned type.
Correspondence to these primitive methods and the selected .NET BitOperations and BinaryPrimitives
overloads remains a runtime assumption backed by exact signature checks and boundary/runtime
comparisons.
See [SIMD](SIMD.md) and [OPCODES](OPCODES.md).

`T.CreateTruncating<S>(S)` between the primitive integer types, native integers at 64 bits, is
modelled from the pinned .NET 11 sources, such as
[Int64.cs](https://github.com/dotnet/runtime/blob/v11.0.0/src/libraries/System.Private.CoreLib/src/System/Int64.cs):
the value itself when `S` is `T`, and otherwise the unchecked cast performed by the target's
`TryConvertFromTruncating` or the source's `TryConvertToTruncating`. The model reads the source
at its width and signedness and keeps that integer modulo `2^n` for the target's width `n`.
Correspondence remains an assumption backed by exact signature checks and runtime comparisons of
every pair.
`char` converts as a 16-bit unsigned integer, as [Char.cs](https://github.com/dotnet/runtime/blob/v11.0.0/src/libraries/System.Private.CoreLib/src/System/Char.cs) and the integer types' conversions to and from it do.
A call of `INumberBase<T>.CreateTruncating<S>` under `constrained. T` runs the same model.
That rests on a second assumption: the runtime binds the slot to `T`'s own `CreateTruncating`, which each integer type declares publicly and `char` implements explicitly.
`Tests.TruncatingConversions.slot_runs_declared_conversion` states that the slot and the declared method resolve to one model, and the `char` slot is compared with the runtime from every source.

The runtime table owns the static `System.Math.DivRem` and `System.Math.BigMul` call entries.
Each overload binds the raw MemberRef declaration to the selected closed signature and external
target. A tuple result requires both raw fields to match the declared integer, default packing,
natural alignment, and two consecutive element-width fields in the checked layout.

`Math.DivRem` and the 32-bit and signed 64-bit `Math.BigMul` overloads are modelled from the
pinned .NET 11 `Math.cs` source: the quotient reuses CIL `div`, narrow operands divide in
`int` and wrap, and the remainder is `left - quotient * right`. The equal-width tuple layout is
recomputed from metadata and probed at run time. Correspondence to the runtime remains an
assumption backed by exact signature checks and boundary comparisons that include both faults.

`System.Int128` values are the `v128` of their 16 little-endian bytes: `Int128` is a sequential
struct of `_lower` then `_upper` on little-endian targets, and every admitted profile is
little-endian. Without a layout, no field, array, pointer or indirect access to one is admitted,
so its 16-byte runtime alignment never enters a computed layout. The Lean checker enforces this
too: `objectShapeAdmitted` refuses every object instruction on `Int128`, and the `Unsafe` helpers
take no `Int128` type argument. `Math.BigMul(long, long)` and
the `Int128` `+`, `-`, `>>` and `long` conversions are modelled from the pinned .NET 11
`Int128.cs`, `Int64.cs` and `Math.cs` sources; correspondence remains an assumption backed by
exact signature checks and runtime comparisons.
