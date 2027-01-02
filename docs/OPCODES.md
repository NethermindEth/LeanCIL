# CIL opcode support

Read this page to find whether `leancil extract` accepts an instruction or runtime call in your
method, and under which restrictions. The table below lists every opcode encoding the translator
handles. It is an inventory of implemented behaviour: it does not claim that every listed
opcode/operand combination has its own regression test, or that the model is equivalent to every
.NET runtime. Opcode meanings follow ECMA-335 as amended by the augments listed in the
[specification baseline](SOUNDNESS-SPEC.md).

- A row marked "Complete within the admitted model" implements the opcode's operation for its
  admitted operands; ordinary stack and value validity checks still apply.
- A row marked "Partial" lists additional type, layout, control-flow or runtime restrictions.
  Unsupported operand shapes can fail during checked execution even when translation succeeds.
- Extraction rejects every opcode the table does not list.

Every row is subject to the common target restrictions: Release IL-only .NET 11 assemblies,
64-bit little-endian execution, admitted types, exception clauses limited to typed catch and
finally, and validated reachable control flow. Ordinary managed calls must have an acyclic
extraction order; checked tail transfers may form cycles. A translated method still requires a
proof of the desired property; exhausted fuel, invalid states and unsupported operations are
failures, never implicit successes.
Release configuration does not guarantee that a compiler emits only supported instructions:
a filter or fault clause, for example, is rejected. A runtime-async method, which carries
the `Async` implementation flag, is rejected as an entry and as a callee: its body returns the
awaited result and the runtime builds the declared task.

## Translated opcodes

Ranges include every numbered form between the endpoints, and `.s` is the short encoding of the
same operation. Native `nint`/`nuint` values use `i64` on the validated 64-bit target. Extraction
tracks stack types and emits mixed native/int32 operations unchanged. For mixed wrapping
arithmetic, bitwise operations, comparisons and signed compare-and-branch, `CIL.step`
sign-extends the int32 operand before it evaluates the instruction (`CIL.widenMixed`), and the
checked interpreter reaches that widening only through `CIL.step`; scalar `clt.un`/`cgt.un`
sign-extend it too, matching the admitted runtime. Division and remainder sign-extend the int32
operand; overflow-checked arithmetic sign-extends it for the signed forms and zero-extends it for
the unsigned forms. Memory operations and calls never widen their operands, and arithmetic faults
and branch targets are those of the same-width instruction. Invalid native/int64 mixtures are
rejected. Mixed native/int32 unsigned branches (`bne.un`, `blt.un`, `bgt.un`, `ble.un`, `bge.un`,
including short forms) are rejected because CoreCLR widening depends on operand provenance; insert
an explicit `conv.i` or `conv.u` to select same-width semantics. The rows below describe scalar
operands after this widening; other mixed widths are unsupported.

`i32` and `i64` refer to the model's 32- and 64-bit integer stack values; managed references are
separate values and are not integer addresses.

Same-assembly enums backed by `sbyte`, `byte`, `short`, `ushort`, `int`, `uint`, `long` or
`ulong` execute as their underlying integer type in every operation below, including fields,
argument homes and typed memory instructions, and unnamed values are supported
([integer enums](SOUNDNESS-RUNTIME.md#integer-enums)). Boxing, `System.Enum` methods and
external enum dependencies are not supported.

| Opcodes | Status | Implemented behaviour and restrictions |
| --- | --- | --- |
| `newarr` | Partial | Fresh zero-initialized primitive integer, same-assembly enum, validated reference-free aggregate and integer-vector arrays, including native integers, `bool` and `char`. Composite element sizes must be positive and fit the CoreCLR 16-bit component-size field; byref-like elements are rejected. Int32/native lengths must be nonnegative and at most the .NET 11 CoreCLR ceiling `0x7fffffc7`; negative lengths and native counts above `0x7fffffff` raise `System.OverflowException`. Counts between `0x7fffffc8` and `0x7fffffff` inclusive raise `System.OutOfMemoryException` before allocation. Identity and resource premises are in [arrays, views and bulk memory](SOUNDNESS-RUNTIME.md#arrays-views-and-bulk-memory). `newarr` of an admitted class or of `string` allocates an [array of class references](SOUNDNESS-RUNTIME.md#arrays-of-class-references) charged to any explicit heap budget. A short budget is the model's `allocationFailure`. |
| `ldlen` | Partial | Length of a supplied integer, enum, reference-free aggregate or integer-vector array, including one loaded from a [value-array field](SOUNDNESS-RUNTIME.md#value-array-fields), or typed handler table, returned as a native integer. Null raises `System.NullReferenceException`. Also the length of an [array of class references](SOUNDNESS-RUNTIME.md#arrays-of-class-references). |
| `ldelema` | Partial | Checked element reference into a supplied integer, enum, reference-free aggregate or integer-vector array, decoded from the body with its type token as the element type; the method's checked layouts give the element's width. The type token must match the array element type; null and bounds checks precede address formation. Grants no read/write authority and does not make uninitialized contents readable. References retain allocation lifetime across locals, calls and returns. Rejected by name on an array of class references, whose element slots hold references. |
| `readonly.` | Partial | In executable code, modifies an immediate `ldelema` and decodes to `nop`. Unreachable code can also contain a [prefixed rectangular array address call](#block-memory-and-alignment-prefixes). A trailing prefix and branches into the following instruction are rejected. Produces a restricted reference that remains readonly through byref locals, arguments and returns. Scalar and field reads are allowed and field addresses and element or byte offsets keep the restriction, while stores, field stores and adapters that would discard the restriction fail. Other authorized aliases can still update the backing bytes. |
| `ldelem.i1`, `ldelem.u1`, `ldelem.i2`, `ldelem.u2`, `ldelem.i4`, `ldelem.u4`, `ldelem.i8`, `ldelem.i`, `ldelem` | Partial | Checked integer array reads; narrow loads extend according to the opcode. Typed `ldelem` also supports validated aggregate and integer-vector tokens, matching the exact array element identity and width; it is rejected by name on an array of class references. Scalar reads require initialized bytes; aggregate/vector snapshot reads retain initialization masks. All reads require read authority. `ldelem.i` and typed `ldelem` also select typed entries from supplied handler tables. |
| `ldelem.ref`, `stelem.ref` | Partial | Element loads and stores of an [array of class references](SOUNDNESS-RUNTIME.md#arrays-of-class-references). Null raises `System.NullReferenceException`, then an index read unsigned at or past the length `System.IndexOutOfRangeException`; a store then raises `System.ArrayTypeMismatchException` when the stored instance's class does not derive from the element class, and null is always storable. Elements of a `string` array are opaque references. Storing a value whose runtime type is not a class, such as an array, is unsupported. |
| `stelem.i1`, `stelem.i2`, `stelem.i4`, `stelem.i8`, `stelem.i`, `stelem` | Partial | Checked integer array stores; narrow stores truncate. Typed `stelem` requires a matching integer, enum, aggregate or integer-vector token and is rejected by name on an array of class references. Stores require write authority; scalar stores initialize the selected element, while aggregate/vector stores preserve snapshot initialization masks. |
| `ldc.i4`, `ldc.i4.s`, `ldc.i4.m1`, `ldc.i4.0` to `ldc.i4.8` | Complete within the admitted model | Push the encoded 32-bit integer constant. |
| `ldc.i8` | Complete within the admitted model | Push the encoded 64-bit integer constant. |
| `ldnull` | Partial | Push the one object null for truth tests, [value-array null tests](#reference-observations), identity comparison with class instance references, stack shuffles/discard, or a supplied supported array, typed handler-table or [class instance](SOUNDNESS-RUNTIME.md#class-instances) slot/call/return. Other object-typed values and object-null/managed-pointer mixtures are unsupported. |
| `ldstr` | Partial | Push the object the caller bound to the literal's text in `Memory.literals`. An unbound text stops as unsupported. Memory is unchanged. The opaque [string](SOUNDNESS-RUNTIME.md#string-literals) supports passing, storage, identity comparison and null tests. Literal loads in a folded throw or a folded interpolation emit `nop`. A construction bound to its CoreLib constructor keeps its literal load. The extractor accepts well-formed UTF-16 literals and rejects an unpaired surrogate in their text. |
| `nop` | Complete within the admitted model | Advance without changing the stack or memory. |
| `dup`, `pop` | Complete within the admitted model | Duplicate or discard a supported stack value; stack underflow fails. |
| `ldarg`, `ldarg.s`, `ldarg.0` to `ldarg.3` | Partial | Load admitted argument values; struct instance methods have a managed-reference `this` at index zero, and instance methods of admitted classes an object-reference `this`; a `string` argument is an opaque object reference (see [class instances](SOUNDNESS-RUNTIME.md#class-instances)); the step truncates a parameter declared as a narrow integer, or as an enum over one, to that width and sign- or zero-extends it to `i32`, reading the width from the method's signature. Reference values undergo validity checks. |
| `starg`, `starg.s` | Partial | Assign a private parameter home using its declared storage type. Narrow stores truncate; byref assignment changes the private reference slot. Does not overwrite the caller's by-value source. |
| `ldarga`, `ldarga.s` | Partial | Address the same private parameter home read by `ldarg` and written by `starg`; for a span parameter, push a home that names the parameter's slot, whose view each consumer reads when it runs. Addresses expire when the frame returns. Taking the address of a byref parameter is rejected; nested-reference storage is unsupported. |
| `ldloc`, `ldloc.s`, `ldloc.0` to `ldloc.3` | Partial | Load admitted scalar, vector, aggregate or managed-reference locals. Narrow integers are sign- or zero-extended to `i32`; initialization and lifetime rules apply. |
| `stloc`, `stloc.s`, `stloc.0` to `stloc.3` | Partial | Store values compatible with the declared local storage kind; narrow integer locals truncate an `i32` to their physical width. No general object or reference-bearing aggregate storage. |
| `ldloca`, `ldloca.s` | Partial | Form a checked reference to byte-backed local storage; for a span local, push a home that names the slot, whose view each consumer reads when it runs, so a later store to the local is visible through the address. Taking the address of a managed-reference local is explicitly unsupported. |
| `neg` | Partial | Wrapping negation of an `i32` or `i64`; the signed minimum maps to itself. No floating-point or reference operands. |
| `add` | Partial | Wrapping arithmetic on two `i32` values or two `i64` values, plus the mixed native/int32 cases described above. Also accepts a checked reference and an int32 or native integer byte offset in either operand order, preserving allocation identity and its readonly restriction and checking lifetime and bounds when forming the result. Supplied immutable native handler tables also admit checked byte-offset addition. No floating-point operands or arbitrary numeric address fabrication. |
| `sub` | Partial | Wrapping scalar subtraction; also subtract an int32/native byte offset from a checked reference, preserving its readonly restriction, or compute the native byte difference of two live references within one allocation. Null, cross-allocation differences and invalid resulting positions fail. |
| `mul` | Partial | Wrapping arithmetic on two `i32` values or two `i64` values, plus the mixed native/int32 cases described above. No floating-point or reference/pointer operands. |
| `div`, `div.un`, `rem`, `rem.un` | Partial | Same-width `i32`/`i64` quotient or remainder. Signed quotient truncates toward zero; signed remainder follows the dividend sign. Zero divisors fault. Signed minimum with divisor -1 faults for both signed operations under the admitted runtime assumption. Also the mixed native/int32 cases described above. No floating-point operands or other mixed widths. A typed catch can take either fault; see [Throws](#throws). |
| `add.ovf`, `sub.ovf`, `mul.ovf`, `add.ovf.un`, `sub.ovf.un`, `mul.ovf.un` | Partial | Checked signed/unsigned arithmetic on same-width `i32`/`i64`, plus the mixed native/int32 cases described above. Compute the mathematical integer result, then reject values outside the destination range with a located overflow fault, which a typed catch can take; see [Throws](#throws). No floating-point or reference arithmetic. |
| `and`, `or`, `xor`, `not` | Partial | Bitwise operations on `i32`/`i64`. `and`, `or` and `xor` also take the mixed native/int32 cases described above, sign-extending the int32 operand; `not` has one operand. No other mixed widths. |
| `shl`, `shr`, `shr.un` | Partial | Shift an `i32`, `i64` or native integer by an `i32` or native integer count, masked modulo the value width under the admitted runtime. `shr` is arithmetic; `shr.un` is logical. Native counts normalize to their low 32 bits; ordinary `int64` counts and reference operands are rejected by extraction and its certificate. |
| `conv.ovf.i1`, `conv.ovf.u1`, `conv.ovf.i2`, `conv.ovf.u2`, `conv.ovf.i4`, `conv.ovf.u4`, `conv.ovf.i8`, `conv.ovf.u8`, `conv.ovf.i`, `conv.ovf.u`, and each corresponding `.un` form | Partial | Checked conversion from `i32`/`i64`, preserving the mathematical value or producing a located overflow fault. `.un` interprets the input as unsigned; the destination controls the accepted range. Narrow results occupy `i32`; native destinations use the validated 64-bit profile. No floating-point or reference conversions. |
| `conv.i4`, `conv.u4` | Partial | `i64` to low 32 bits; `i32` identity. No floating-point or reference conversions. |
| `conv.i1`, `conv.i2` | Partial | Truncate an `i32` or `i64` to eight or sixteen bits, then sign-extend to an `i32` stack value. |
| `conv.u2` | Partial | Truncate an `i32` or `i64` to sixteen bits, then zero-extend to an `i32` stack value. |
| `conv.u1` | Partial | Low eight bits of an `i32` or `i64`, zero-extended to an `i32` stack value. |
| `conv.u8` | Partial | Zero-extend `i32` to `i64`, or preserve an `i64`. |
| `conv.i8` | Partial | Sign-extend `i32` to `i64`, or preserve an `i64`. No floating-point or reference conversions. |
| `conv.i` | Partial | Sign-extend an integer `i32` to the admitted 64-bit native width, or preserve an `i64`. No pointer/reference or floating-point conversion. |
| `conv.u` | Partial | Zero-extend `i32` to native width or preserve `i64`. A [local address passed to a span constructor](SOUNDNESS-EVIDENCE.md#folded-instruction-patterns) stays an allocation-relative reference. Conversion of a reference to an integer address is unsupported. |
| `clt`, `clt.un`, `cgt`, `cgt.un`, `ceq` | Partial | Same-width `i32`/`i64` comparisons, returning `i32` zero or one, plus the mixed native/int32 cases described above, which sign-extend the int32 operand for all five instructions including `clt.un` and `cgt.un`. `clt` and `cgt` are signed; `.un` comparisons are unsigned. `ceq` additionally supports checked reference equality, [value-array null tests](#reference-observations), identity of class instance references and exact closed `typeof` reference results as described below; `cgt.un` tests a class instance reference or value array against null; `clt.un` and `cgt.un` additionally order live references within one allocation. Signed reference ordering is unsupported. No floating-point/unordered comparisons. |
| `br`, `br.s` | Partial | Unconditional branch to an admitted instruction boundary, including backward edges and self-loops. |
| `leave`, `leave.s` | Partial | Empty the evaluation stack and exit protected ranges and catch handlers. Each finally whose protected range holds the `leave` but not its target runs first, innermost first, and its `endfinally` resumes the transfer. The target may not lie inside a handler other than the current one or after the first instruction of a protected range the `leave` is outside, and a `leave` may not exit a finally handler. |
| `endfinally` | Partial | End the innermost finally handler that holds it and resume the pending `leave`, or raise again the exception that entered the handler. The innermost enclosing region must be a finally handler. Bodies without clauses reject this opcode even in unreachable code. |
| `switch` | Partial | Pop an `i32` unsigned table index; branch to its target or fall through when outside the table. Empty and duplicate-target tables are supported. Every encoded target must be a valid instruction boundary and fold entry. Known int32 selectors prune untaken arms; otherwise every arm and the fallthrough participate in dependency and stack analysis. |
| `sizeof` | Partial | Push the validated storage width as `i32` for admitted integer types (including Boolean/char), same-assembly explicit- or sequential-layout reference-free aggregates, or the integer vectors listed below. Native integers use eight bytes under the validated profile. Closed same-assembly generic structs require validated sequential layouts. No reference types, floating-point or unsupported generic layouts. |
| `brfalse`, `brfalse.s`, `brtrue`, `brtrue.s` | Partial | Zero/nonzero tests of `i32` or `i64`. Also accepts checked references, including readonly references and null, and tests value arrays for null. Admitted forward and backward successors. |
| `blt`, `blt.s`, `bge`, `bge.s`, `bgt`, `bgt.s`, `ble`, `ble.s` | Partial | Signed comparison of same-width `i32`/`i64`, plus the mixed native/int32 cases described above, which sign-extend the int32 operand, branching to admitted forward or backward targets. |
| `blt.un`, `blt.un.s`, `bge.un`, `bge.un.s`, `bgt.un`, `bgt.un.s`, `ble.un`, `ble.un.s` | Partial | Unsigned comparison of same-width `i32`/`i64` or two live references within one allocation, branching to admitted forward or backward targets. Cross-allocation reference ordering is unsupported. |
| `beq`, `beq.s`, `bne.un`, `bne.un.s` | Partial | Equality/inequality of same-width `i32`/`i64`, branching to admitted forward or backward targets. `beq` and `beq.s` also take the mixed native/int32 cases described above, sign-extending the int32 operand; `bne.un` and `bne.un.s` reject a mixed pair. Also supports checked reference equality, [value-array null tests](#reference-observations) and exact closed `typeof` reference comparisons as described below. No floating-point comparison. |
| `ldind.i`, `stind.i` | Partial | Native-width integer load/store through checked managed references; eight bytes on the admitted target, with the same allocation, permission and lifetime checks. A native handler-table cursor also supports authenticated pointer loads through `ldind.i`; stores to these immutable tables are unsupported. |
| `ldind.i8`, `stind.i8` | Partial | Eight-byte integer load/store through a checked reference. Allocation bounds, permissions, initialization and lifetime rules apply; arbitrary numeric addresses are not accepted. |
| `ldind.i1`, `ldind.u1`, `ldind.i2`, `ldind.u2`, `ldind.i4`, `ldind.u4` | Partial | One-, two- or four-byte integer loads through a checked reference. Signed narrow loads sign-extend and unsigned loads zero-extend to `i32`; both four-byte forms return the same `i32` bits. Aggregate snapshots and numeric addresses are rejected. |
| `stind.i1`, `stind.i2`, `stind.i4` | Partial | Store the low one, two or four bytes of an `i32` through a checked reference. Allocation bounds, write permissions and lifetime apply; adjacent bytes remain unchanged. |
| `ldfld`, `ldflda`, `stfld` | Partial | Fields in same-assembly, validated explicit- or sequential-layout, reference-free value types, and `Item1`/`Item2` of an equal-width primitive `ValueTuple<T1, T2>`, `Item1`/`Item2`/`Item3` of an equal-width primitive `ValueTuple<T1, T2, T3>` (see [value tuples](SOUNDNESS-RUNTIME.md#value-tuples)). Supported field storage is `sbyte`, byte/Boolean, `short`, `ushort`/`char`, 32-bit integer, 64-bit integer, native integer, integer-backed enum or nested reference-free aggregate. Nested snapshots and assignments copy all field bytes, including padding, and a nested struct loaded through a reference keeps uninitialized bytes such as padding as a snapshot with their flags. A scalar field of a snapshot loads when its own bytes are initialized and is `unsupported` otherwise. Narrow stores truncate; narrow loads sign- or zero-extend to `i32` according to field metadata. `ldfld` accepts an aggregate byte snapshot or reference, including a readonly reference; `ldflda` of a readonly reference yields a readonly field reference, and `stfld` through one faults as unwritable. On an admitted [class instance](SOUNDNESS-RUNTIME.md#class-instances), `ldfld` and `stfld` access integer, Boolean, Char and enum fields of its class or any base, fields typed as a class (opaque when the class is outside the model) or as an array of an admitted class or `string`, and [value-array fields](SOUNDNESS-RUNTIME.md#value-array-fields) typed as a single-dimensional array of integers, Booleans, chars, enums, reference-free structs or integer vectors; a null receiver throws `NullReferenceException`. A [struct-typed class field](SOUNDNESS-RUNTIME.md#struct-typed-class-fields) has an allocation of its own: `ldfld` and `stfld` copy its bytes and `ldflda` addresses its start, so accesses through the address are bounded by the field. For [selected calls on an `Int32` instance field](CONTRACT-INTERFACES.md#reading-and-exchanging-an-integer-field), resumable execution retains the receiver and field identity through `ldflda`. Ordinary execution refuses that address. Extraction rejects all other class field addresses and fields of unsupported types. The decoder reads no field of a generic class instance. A byref-like struct reached by address may also declare `Span<T>` and `ReadOnlySpan<T>` fields: `stfld` assigns a view after checking that its storage outlives the struct, `ldfld`, `ldflda` and span operations on the field's address read the view the field holds, and `ldflda` faults unless the struct's home records the field's declared span type; `ldfld` on such a struct's value rather than its address is refused at admission ([span fields](SOUNDNESS-RUNTIME.md#span-fields-in-ref-structs)). No other managed objects, auto-layout structs or static fields through these opcodes. |
| `ldobj`, `stobj` | Partial | Load/store admitted integer types through checked references, with narrow truncation/extension derived from the validated type token. Also copy validated aggregates of 1 to 65,536 bytes or admitted Vector128/256/512 integer values, retaining initialization masks. No general objects, reference-bearing storage or floating-point tokens. Native-integer tokens use eight-byte storage. `ldobj` of an admitted span type copies the view addressed by the immediately preceding argument, parameter-address or local-address load, reading a local or parameter home when the load runs; it faults on any operand other than a span view, a null reference with `nullDereference`; span `stobj` is rejected. |
| `cpobj` | Partial | Copy validated integer, aggregate or admitted Vector128/256/512 integer storage through checked references. Requires initialized readable source and writable destination; self-copy is supported, partial overlap is rejected. No reference-bearing or floating-point tokens. |
| `initobj` | Partial | Zero the validated width of an admitted integer type, same-assembly explicit- or sequential-layout aggregate, or admitted Vector128/256/512 integer value. A checked `ldloca; initobj` pair resets an admitted span local to its empty view. Byte initialization leaves neighboring storage unchanged. No managed-object initialization. |
| `ldsfld` | Partial | Loads a `static readonly` integer, enum or reference-free struct field of the selected assembly or a pinned reference under `--assume-initialized` for the declaring type ([static readonly values](#static-readonly-values)). If the extractor cannot compute an integer or enum value, the load uses the caller's [static binding](#unknown-readonly-values). [Primitive arrays](#readonly-primitive-arrays) of the selected assembly load as read-only views when their elements are fixed. Arrays with writable elements and [closed generic singletons](#closed-generic-singleton-getters) load from caller bindings. System.Runtime's `BitConverter.IsLittleEndian` is the profile constant `true`, and System.Runtime's `string.Empty` loads the interned empty literal as `ldstr ""` does ([strings](SOUNDNESS-RUNTIME.md#string-literals)). The cache and singleton loads of a [cached delegate](SOUNDNESS-RUNTIME.md#cached-delegates) passed to `string.Create` fold to `nop`. Other static fields are rejected. |
| `ldsflda` | Partial | Address of validated same-assembly static readonly RVA data, or a constructor-initialized readonly value under the initialization assumption. Uses identity-keyed immutable storage with checked write denial. See [static span tables](#static-span-tables) and [static readonly values](#static-readonly-values). Not arbitrary static fields or mutable global state. |
| `call` | Partial | Acyclic calls to supported static methods, reference-free struct instance methods (including direct constructor calls) or instance methods and constructors of admitted classes, which run the named body on an object-reference `this` ([class instances](SOUNDNESS-RUNTIME.md#class-instances)), in the same assembly or a pinned `--reference` assembly ([CLI](CLI.md#extract-from-referenced-assemblies)), concrete generic-method specializations, or exact runtime/intrinsic signatures in the allowlist, including integer BinaryPrimitives byte-span transfers and no-read span/array accessors. System.Runtime's `string.Create` with a compiler-cached delegate enters its lambda over a [created string](SOUNDNESS-RUNTIME.md#created-strings). Closed generic declaring types are admitted for static calls, including nested owners; validated closed sequential structs also admit direct instance methods and constructors, and closed generic classes admit non-virtual instance methods on an object-reference `this` ([closed generic class receivers](SOUNDNESS-RUNTIME.md#closed-generic-class-receivers)). No arbitrary external calls, instance methods of classes that are not admitted or virtual dispatch through `call`. |
| `newobj` | Partial | Same-assembly constructors of validated reference-free structs: zero-initialize caller-owned storage, invoke the constructor with managed-reference `this`, then return a checked value snapshot. An unlinked `newobj` runs the exact external constructor model and pushes its result. This covers `Span<T>` and `ReadOnlySpan<T>` constructors over checked existing storage for supported integer, enum, aggregate and integer-vector elements, from a single reference, `(void*, int)`, an array, or `(array, start, length)`, the item-wise constructor of a [value tuple](SOUNDNESS-RUNTIME.md#value-tuples) pair or triple of one integer type, and System.Runtime's `new string(char, int)`, which throws for a negative count, returns `string.Empty` for zero and otherwise allocates a [created string](SOUNDNESS-RUNTIME.md#created-strings). Also constructors of admitted non-abstract classes, which allocate a fresh [class instance](SOUNDNESS-RUNTIME.md#class-instances), and a zeroed allocation for each of its struct-typed fields, charged to any explicit `Memory.heapBudget` (`allocationFailure` when short) and push it once the constructor returns; the constructor's `System.Object::.ctor()` call runs a runtime model that only consumes its receiver. `new List<T>()` and `new List<T>(int)` over an integer, Boolean or Char `T` run their [list models](SOUNDNESS-RUNTIME.md#lists). Unsupported generic constructors, constructors of generic classes and cyclic dependencies are rejected. |
| `ldtoken` | Partial | A type token pushes its scoped runtime handle in a decided closed type test. A static data field token supplies the field address for `RuntimeHelpers.CreateSpan<T>` (see below). Other tokens are rejected. |
| `throw` | Partial | A [folded throw](#throws) raises a located `.thrown raised` fault for the checked exception type. Arguments may be literal strings or null. Two argument exception constructors also permit a parameter name loaded with `ldarg`. `ArgumentException(string)` also accepts a direct default interpolation. A protected throw needs a live object and cannot use this fold. An operand-free `throw` reads the top object reference. Null raises `.nullReference`. A live supported exception raises its runtime type. A live instance of a declared subclass of `System.Exception` raises `.thrownClass` with its exact class. A [bound CoreLib constructor](SOUNDNESS-EVIDENCE.md#folded-instruction-patterns) runs its body and `throw` raises the object it builds. |
| `constrained.`, `callvirt` | Partial | An adjacent prefix and `callvirt` (instance slot) or `call` (static interface slot) resolve to a concrete struct implementation or the most specific static interface body in the extracted and pinned assemblies. See [constrained struct calls](#constrained-struct-calls). Unprefixed `callvirt` checks the receiver for null. A non-virtual method of an admitted class or of a closed generic class runs its named body. A virtual method of an admitted class dispatches through a [checked table](SOUNDNESS-EXECUTION.md#virtual-dispatch). External `ArrayPool<T>.Rent` and `Return` select their exact [shared-pool models](ARRAYPOOL.md). `List<T>.Count`, `Add`, the indexer and `Clear` over an integer, Boolean or Char `T` select their [list models](SOUNDNESS-RUNTIME.md#lists). |
| `castclass`, `isinst` | Partial | Test an object reference, or an opaque reference a field typed `object` or as a generic class instance held, against an admitted class other than `System.Object`: null passes, and an instance whose lineage lacks the class gives null (`isinst`) or throws `System.InvalidCastException` (`castclass`); see [class instances](SOUNDNESS-RUNTIME.md#class-instances). Interfaces, `System.Object`, value types and classes that are not admitted are rejected by name. |
| `ldftn` | Partial | Exact static same-assembly managed method addresses, retaining scoped identity and closed signature. Also the non-virtual instance method of a compiler-cached lambda delegate passed to `string.Create`, whose body never reads its receiver ([cached delegates](SOUNDNESS-RUNTIME.md#cached-delegates)). Callable values have no numeric address representation. See typed indirect dispatch below. |
| `calli` | Partial | Static default-managed signatures over admitted integer/enum, reference-free aggregate and integer-vector values, and managed references to these types. The pointer must identify an authenticated catalog entry with the exact signature. Ordinary indirect calls select a forward target; tail calls permit cycles. Supplied immutable native tables also admit checked byte offsets and `ldind.i` with authenticated target provenance. No unmanaged conventions or arbitrary numeric targets. |
| `tail.` | Partial | Every tail call must return the enclosing method's result type and immediately precede `ret`. Reachable `call` and `calli` transfers take exactly their arguments and optional function pointer, retire caller storage and revalidate argument lifetimes. Admitted same-assembly transfers may form cycles. A reachable virtual, imported or intrinsic tail call is unsupported. An unreachable `tail. callvirt ret` with an instance target is admitted with a hole at each dead instruction. |
| `ret` | Partial | Return from an admitted method with exactly zero or one result according to its signature. Narrow integer results are truncated and sign- or zero-extended to `i32`. The checked model validates returned references and rejects references that escape expired local storage. Rejected inside a protected range or handler. |
| `initblk`, `cpblk` | Partial | The decoded `initblk` and `cpblk` instructions carry the alignment of an immediately preceding `unaligned.` prefix, or eight without one. Execution checks managed references, the unsigned 32-bit count, alignment and access. Nonempty overlapping copies are rejected. A typed catch can take a null address of a nonempty block; see [Throws](#accesses-through-a-null-reference). |
| `unaligned.` | Partial | Values 1, 2 and 4 before supported ordinary or block memory accesses, where it decodes to `nop`; any other value, an instruction it does not modify, a body ending in it, malformed prefix sequences and interior branch targets are rejected. |
| `localloc` | Partial | Frame-owned storage within an explicit per-activation quota; checked initialization, alignment and expiry. See [dynamic stack allocation](#dynamic-stack-allocation). |

## Typed indirect dispatch

Managed function pointers can be held in typed locals or supplied as parameters. Supplied
immutable single-dimensional handler tables support `ldlen`, `ldelem.i` and `ldelem` of the table's
own pointer type; each entry has one
exact signature and must name a non-null catalog target. A null table raises
`NullReferenceException`, and an invalid index raises `IndexOutOfRangeException`.

An `ldftn` instruction carries the metadata identity and signature. Its address link records
where the extractor checked that identity. Taking an address adds no callee to program closure.
A `calli` instruction carries its signature and tail flag. Its indirect link supplies the catalog.
Relocation updates the indices of callable targets and preserves the address link's extraction index.

The catalog holds closed same-assembly `ldftn` targets and already extracted methods with
matching signatures. An open address such as `&Algo<TGas>.Run` in a generic body is catalogued
only through a specialized body that takes it, so a supplied table can reach a generic target
only if some extracted body takes that closed address. Each entry binds the scoped metadata
identity, generic arguments and program index to an extracted body, and pointer identities
survive linking. Supported signatures have primitive integer, enum, reference-free aggregate or
integer-vector parameters and results, managed references to those types, and void results.
The extractor matches catalog entries and stack slots by the calling convention, receiver flags,
result and ordered parameter types in pinned metadata. Named types retain their assembly,
namespace and nesting. Closed generic structs retain their type arguments.

Supplied immutable `nint*` tables admit byte-offset addition in either operand order, `ldind.i`
and native target locals. Offsets are int32 or native integers; other scalar types are rejected.
An explicit binding identifies the static allocation and authenticated catalog identities;
numeric bytes alone cannot establish callable provenance
([struct instance calls](SOUNDNESS-RUNTIME.md#struct-instance-calls)). Loads check bounds,
eight-byte alignment, initialization and read authority; a one-past reference can be formed but
not loaded. Each body requires one exact supported managed indirect-call signature; handler
signatures carrying native table pointers are not supported.

Table allocation, updates, null entries, pointer fields and numeric-address conversions are
not supported, so mutable raw-pointer dispatch tables are not supported. All-tail cycles are
supported; mixed ordinary/tail recursive graphs may be rejected. Tail cycles consume ordinary
execution fuel; admitting a cycle neither proves termination nor makes exhaustion successful.

## Dynamic stack allocation

`localloc` accepts an unsigned int32 or native byte count as its sole stack operand. It creates
fresh allocation-relative storage owned by the current activation. The caller supplies
`Memory.stackLimit`, a per-activation quota up to 65,536 bytes; its default is zero. Each nonempty
request charges its size rounded to 16 bytes. Insufficient quota produces a distinct
`stackAllocationFailure`; a zero request returns null and consumes no quota.

The method's `localsinit` flag, which the extracted body records as `DeclaredSignature.initLocals`,
controls zero initialization. Otherwise bytes remain unreadable until written. Checked pointer offsets, typed loads and stores, and admitted span construction
retain allocation bounds and authority. Returning a reference or span into expired stack storage
fails. Numeric address fabrication and general pointer casts are unsupported.

The quota is a deployment premise; it does not measure the physical stack. Ordinary frame and
call overhead are outside it; see
[the soundness boundary](SOUNDNESS-EXECUTION.md#definitions-and-proved-properties).

## Reference observations

Reference truth tests and equality check lifetime and formation but need no read authority or
initialized bytes, and readonly references keep their write restriction. Equality within one
allocation compares offsets, and interior references into separate allocations are unequal.
Cross-allocation comparisons involving an end sentinel are rejected, and comparing invalid or
expired references fails, even when both operands are identical. The reason and the runtime
address premise are in [reference observations](SOUNDNESS-EVIDENCE.md#reference-observations).

An `ldnull` object is tracked separately from managed references and cannot be stored or passed
as a managed pointer. `Unsafe.NullRef<T>` values are managed references and can take part in
reference comparisons. Numeric zero never becomes a reference.

A value array can be compared with `ldnull` on either side of `ceq`, `beq` or `bne.un`.
`cgt.un` with the array on the left and null on the right tests presence, as does `brtrue`.
`brfalse` takes the branch on null. These tests validate the array extent without reading
elements. An empty array is non-null. The extractor rejects [identity comparisons between
two value arrays](SOUNDNESS-RUNTIME.md#arrays-views-and-bulk-memory).

The managed-reference overloads of `Unsafe.AreSame`, `IsAddressLessThan` and
`IsAddressGreaterThan` use these checked comparisons; a call keeps its `call`, which runs the
comparison the runtime model table gives its exact closed reference. Ordering and
`Unsafe.ByteOffset(origin, target)` require two live references in the same allocation.
The retained `Unsafe.ByteOffset` call runs the runtime model for its exact generic declaration
and returns the native-width byte displacement from origin to target.
The retained `Unsafe.AddByteOffset` and `SubtractByteOffset` calls move a reference by a
`nint` or `nuint` byte count. The retained `Unsafe.Add` and `Subtract` calls use the checked
element size as their stride. Each overload binds its own open declaration and external target.
`Unsafe.Subtract<T>` accepts `int`, `nint` or `nuint` element offsets for admitted scalar,
aggregate and vector storage. Scaling and subtraction wrap at the native 64-bit width, and the
resulting reference must still be live and in bounds. These operations grant no read or write
authority. The pointer overloads `Unsafe.Add<T>(void*, int)` and
`Unsafe.Subtract<T>(void*, int)` are described under [runtime calls](#runtime-calls-and-simd).

Pointer parameters and locals admit `char` and validated same-assembly integer-enum elements
alongside supported integer, vector and reference-free aggregate storage
([integer enums](SOUNDNESS-RUNTIME.md#integer-enums)). Boolean, floating-point, nested-pointer
and reference-bearing pointees are unsupported.

## Block memory and alignment prefixes

`initblk` writes the low eight bits of its value. `cpblk` accepts a readonly source reference
and needs initialized, readable bytes. Both take checked managed references and an unsigned
32-bit byte count and need writable destination bytes in reference-free storage.
Every nonempty overlapping copy, including
an exact alias, is rejected because CLI overlap behaviour is unspecified. Zero counts access no
memory and permit null references. The lifetime, bounds and authority checks are in
[arrays, views and bulk memory](SOUNDNESS-RUNTIME.md#arrays-views-and-bulk-memory).

Unprefixed block operations require eight-byte alignment. Model-owned 32-bit and 64-bit scalar
local and parameter homes have four- and eight-byte alignment, so aligned block access can
succeed on a 64-bit scalar home; aggregate, vector and narrow homes have byte alignment. An
immediately preceding `unaligned. 1`, `2` or `4` selects that requirement, and the decoder reads
it from the raw instruction before the block opcode. A branch cannot enter between a prefix and
its instruction. Reachable combinations with unsupported modifiers are rejected.

`unaligned.` is also accepted before supported integer `ldind.*`/`stind.*`, `ldobj`/`stobj` and
`ldfld`/`stfld`. These accesses already use byte alignment, so the prefix decodes to a no-op and
bypasses no safety check: `ldfld` and `stfld` after it decode to the same field instruction as
without it. `ldflda` after `unaligned.` is malformed even in dead code. A reachable
`volatile.` access is unsupported.

In unreachable code, a legal `volatile.` access, an access with both `volatile.` and
`unaligned.` in either order, an unmodeled floating-point or reference access with
`unaligned.`, or a valid `no.` sequence leaves an opcode-tagged hole for each prefix
and the instruction it modifies. Static field loads and stores take only
`volatile.`. Each flag in a nonzero `no.` operand must apply to the next instruction
([ECMA-335, III.2.2, III.2.5 and III.2.6](https://ecma-international.org/wp-content/uploads/ECMA-335_6th_edition_june_2012.pdf#page=344)).
Branch and switch targets may enter only at the first prefix. Exception regions cannot split
the sequence. The operand's metadata must still be supported.

An unreachable `volatile. ldsfld` or `volatile. stsfld` can name a C# `static volatile int`
on a non-generic type in the same module. The FieldDef must carry exactly one required
`System.Runtime.CompilerServices.IsVolatile` modifier from `System.Runtime` 11.0.0.0 directly on
`Int32`. Every use of that token in the body must be one of these two prefixed operations.
Bare loads and stores, field addresses, `ldtoken` and reachable volatile operations fail.

An unreachable `readonly. call` can name the runtime-provided `Address` method on a
rectangular array of rank 2 through 32. The element must have a single-byte non-void
primitive signature (Boolean, Char, integer, native integer, floating point, String or
Object). The array must have no explicit sizes and only zero lower bounds. The instance
method takes one Int32 index per dimension and returns a reference to the element, as in
`instance int32& int32[,]::Address(int32,int32)`. Each use needs its own prefix. Both
sites retain opcode-tagged holes. Reachable calls and general array signatures elsewhere
remain unsupported.

Calls to `Unsafe.InitBlock`, `InitBlockUnaligned`, `CopyBlock` and `CopyBlockUnaligned` retain
their call instruction. The runtime model accepts two static overloads per name, one taking byte
references and one taking void pointers. Both use the checked block operation with alignment
eight for the aligned helpers and one for the unaligned helpers. Pointer arguments must come
from admitted allocation-relative references.

## Pointer subtraction and ordering

Pointer subtraction uses byte offsets, signed int32/native displacements and native-width
wrapping arithmetic, followed by the usual formation checks. The difference of two references
in one allocation is native integer bits; `clt.un`, `cgt.un`, `blt.un`, `ble.un`, `bgt.un` and
`bge.un` (including short branches) compare allocation-relative offsets. Both operands must be
non-null, live and well formed; a declared end position is allowed without granting byte access.
Cross-allocation differences and orderings, numeric-minus-pointer and signed reference orderings
are unsupported. `sub.ovf.un` is scalar-only.

## Unsupported opcodes

Supplied arrays admit `sbyte`, `byte`, `short`, `ushort`, `int`, `uint`, `long`, `ulong`,
`nint`, `nuint`, `bool`, `char`, admitted enums, validated reference-free aggregates and
supported integer Vector128/256/512 elements over existing storage
([arrays, views and bulk memory](SOUNDNESS-RUNTIME.md#arrays-views-and-bulk-memory)). Indexing
checks null before bounds; on a valid non-null array, negative and out-of-range indices raise
`System.IndexOutOfRangeException`. Reading the length needs no readable contents. Admitted
reference-free arrays with element sizes from 1 to 65535 bytes can also be allocated with
`newarr`. Array-root address-taking, object identity tests of value arrays, floating-point
elements and reference elements outside [arrays of class
references](SOUNDNESS-RUNTIME.md#arrays-of-class-references) are outside this subset.

Extraction rejects every opcode outside the translated-opcode table. The table below lists
examples of rejected opcodes and forms.

| Area | Examples rejected by extraction |
| --- | --- |
| Debugger and prefixes | `break`, reachable `volatile.` and reachable `no.`. Even dead prefixes require legal operands and targets. Repetition, trailing prefixes and combinations other than `unaligned.` with `volatile.` are refused. |
| Other conversions | Floating-point conversions |
| Other indirect/block memory | `ldind.ref`, floating-point `ldind.*`, `stind.ref`, floating-point `stind.*` |
| Objects, arrays and metadata | `ldstr` of text containing an unpaired UTF-16 surrogate, `box`, `unbox`, `unbox.any`, `castclass` and `isinst` of interfaces, `System.Object`, value types or classes that are not admitted, byref-like, floating-point and non-class reference `newarr`, floating-point `ldelem.*`/`stelem.*` and `ldelem.ref`/`stelem.ref` outside arrays of classes, arrays of interfaces, `object` or other classes outside the model, `ldtoken` of a method or of a type outside a decided type test |
| Static field values | `stsfld`, `ldsfld` and `ldsflda` of fields outside the admitted readonly subset and the folded delegate cache |
| Dispatch and exceptions | Unconstrained `callvirt` of interface methods, of external methods without a registered virtual-call model, or of virtual methods whose hierarchy the table cannot close, `jmp`, `ldvirtftn`, `rethrow`, `endfilter`, filter and fault clauses |
| Floating-point constants | `ldc.r4`, `ldc.r8` |

### Type tests

Closed `typeof(A) == typeof(B)` and `!=` tests use two adjacent
`ldtoken; call Type::GetTypeFromHandle` pairs followed by `Type::op_Equality` or
`op_Inequality`. The extractor checks a static, nongeneric default calling convention and the
`System.Runtime` identities of `Type` and `RuntimeTypeHandle` in the signatures. Each `ldtoken` pushes the handle of its closed type. Each `GetTypeFromHandle` call consumes
that handle and pushes the corresponding runtime type. The operator compares both runtime types
and returns an `i32` Boolean. `ReferenceEquals(typeof(A), typeof(B))` uses operandless `ceq`
for a Boolean result, or short or long `beq` or `bne.un` to branch directly. Execution retains
the instruction positions and branch targets. The feature and scalar certificates use the known
comparison result to prune the unreachable successor.

Types are equal when their metadata is identical, and different when their full names
differ; one full name in two scopes, decorated names and `void` stay undecided. Every
encoded target must be valid, even when unselected. Undecided tests, instructions
between the five, entry into the last four, other `System.Type` members and `Type`
values in locals are rejected. A direct `Object.ReferenceEquals` call is
outside this subset.

### Throws

For `throw new E(...)` with literal or null arguments, the fold recognizes one `ldstr` or `ldnull` per argument followed by an allowlisted `System.Runtime` constructor and `throw`.
Each `ldnull` pushes the null object reference. The string loads and `newobj` emit `nop`.
The `throw` raises the `CIL.ExceptionType` for `E` at the original instruction position.
A `[DoesNotReturn]` helper containing only this pattern is an ordinary call.
The constructor fold checks every argument and requires the constructor and throw to be contiguous.
Each branch into the folded sequence must target its first instruction.

The parameter name can also come from a `string` argument of the throwing method.
The decoder requires `ldstr` then `ldarg` for `ArgumentException(message, paramName)` and the opposite order for `ArgumentOutOfRangeException(paramName, message)`.
The argument load stays live and must name a declared string parameter. The receiver is ineligible.
The fold emits `nop` for the literal and constructor. The fault exposes the exception type and location.
When the [CoreLib constructor is bound](SOUNDNESS-EVIDENCE.md#folded-instruction-patterns), the literal loads and the constructor runs with both arguments.

`throw new ArgumentException($"Unexpected character '{c}'")` also folds when the compiler emits the [default handler sequence](SOUNDNESS-EVIDENCE.md#folded-instruction-patterns).
The handler may format plain `char` and integer values. Alignment, format strings and custom handlers are unsupported.
`ToStringAndClear()` must immediately precede `newobj ArgumentException(string)` and `throw`.
It still allocates an opaque string, so an explicit heap budget stops execution there.
The fault identifies the exception type and throw site. The message text is unavailable.
On the scalar and x64 profiles the [CoreLib constructor is bound](SOUNDNESS-EVIDENCE.md#folded-instruction-patterns): it stores the message and `throw` raises the object it builds.
The bound definitions come from .NET 11.0.0 for Windows x64. Constructions of several bound overloads in one extraction each run their own CoreLib constructor. An ARM64 profile, an extraction with contract imports and a method that [names a type the carried CoreLib rows do not cover](SOUNDNESS-EVIDENCE.md#folded-instruction-patterns) keep the fold.

An operand-free `throw` reads the object reference on top of the evaluation stack. Null raises
`.nullReference` at the throw's original position, including when a branch carries the reference
to the throw. For a live exception object, the model checks the runtime class and its assembly
scope. A class outside `ExceptionType` whose lineage includes `System.Exception` raises
`.thrownClass identity`, where `identity` names its exact runtime class. A typed catch tests
the object against its class and bases. Other classes produce an unsupported outcome. An empty
stack, a scalar operand or an interior object address produces an invalid-state fault.

An [outcome contract](PROOFS-CONTRACTS.md#name-exceptional-outcomes) can name the exact
runtime class of an escaping exception with `some (.declared identity)`.

A fault inside a protected range runs the enclosing clauses innermost first. A typed catch takes
a thrown object whose class or a base in its lineage is the catch class, and its handler starts
with that object on the stack. A catch of `System.Exception` accepts either the System.Runtime
reference or the CoreLib definition of that base. A matching name in another assembly alone
leaves the outcome inconclusive. A finally handler starts with an empty stack and raises the
fault again at its `endfinally`. Clauses must be disjoint or nested with the inner clause listed
first. Control enters a protected range only at its first instruction with an empty stack, leaves
a region only by `leave`, and never falls out of a protected range or handler.

The runtime makes the exception of three kinds of fault, and a typed catch takes each by the
class and CoreLib bases listed here. The fault can come from a callee.

| Fault | Exception class | Bases |
| --- | --- | --- |
| Arithmetic overflow | `System.OverflowException` | `ArithmeticException`, `SystemException`, `Exception` |
| Zero divisor | `System.DivideByZeroException` | `ArithmeticException`, `SystemException`, `Exception` |
| [Listed access](#accesses-through-a-null-reference) through a null managed pointer | `System.NullReferenceException` | `SystemException`, `Exception` |

The catch receives a fresh object of that class, charged to the heap budget. The object can be
tested, compared and thrown again. The model does not know its message or its other fields, so
reading or writing one faults. A heap budget too small for the object makes the outcome
unsupported. A finally handler, or a fault that leaves the method, allocates nothing.

An uncaught fault keeps its kind and location: `.arithmetic .overflow`,
`.arithmetic .divideByZero` or `.memory .nullDereference`. The `raised` field of the state that
`invokeWithFaultState` returns names the exception as `some (.runtime .nullReference)`, for
example. `RaisesCLR` names the two arithmetic exceptions and no memory fault.

Two other kinds of fault are unsupported in a protected range. The first is a fault whose class is
known but which has no object, such as a folded `throw new E(...)`, a call on a null object or an
invalid cast. It runs the finally handlers it crosses and is unsupported at a typed catch. The
second is any other memory fault, including a null dereference outside the
[listed accesses](#accesses-through-a-null-reference). It is unsupported at the instruction that faults.

The divide error of `X86Base.X64.DivRem` is unsupported inside and outside a protected range,
because [optimized code can skip it](SOUNDNESS-RUNTIME.md#faults-in-optimized-code).

#### Accesses through a null reference

An instruction or a modelled library call raises `System.NullReferenceException` when this table
lists it and the address it names is null. `accessedAddresses` in
[NullAccess](../CIL/Safety/NullAccess.lean) holds the list.

| Operation | Address |
| --- | --- |
| `ldind`, `ldobj`, `ldfld`, `ldflda`, `stind`, `stobj`, `stfld`, `initobj` | The address the instruction takes |
| `cpobj` | Source or destination |
| `cpblk`, `Unsafe.CopyBlock`, `Unsafe.CopyBlockUnaligned` | Source or destination, for a count above zero |
| `initblk`, `Unsafe.InitBlock`, `Unsafe.InitBlockUnaligned` | Destination, for a count above zero |
| `Unsafe.Read`, `Unsafe.ReadUnaligned`, `Unsafe.Write`, `Unsafe.WriteUnaligned` | The reference or pointer |
| `LoadUnsafe` and `StoreUnsafe` of `Vector64`, `Vector128` and `Vector256` | The reference, without an element offset or at offset zero |
| `Math.DivRem` and `Math.BigMul` with an `out` parameter | The `out` parameter |
| `BinaryPrimitives.TryRead...`, `MemoryMarshal.TryRead` | The `out` parameter, for a source of any length |
| `MemoryMarshal.Write`, `MemoryMarshal.TryWrite` | The value, when the destination has room for it |
| `CompareTo(T)` of a primitive integer | The receiver |
| `HasValue`, `Value`, `GetValueOrDefault` and the constructor of `Nullable<T>` | The receiver |

A block of zero bytes accesses nothing, so it completes with null addresses. A `TryWrite` into too
short a span returns false without reading its value. An operation that faults before the access,
such as `Math.DivRem` with a zero divisor, raises the exception of that fault.

The model also reports a null dereference where .NET continues or where no comparison with .NET
covers the access. These operations are unsupported in a protected range when an address is null:

- `Unsafe.ByteOffset` and `sub` of two references or pointers compute a distance in .NET.
- `Unsafe.Add`, `Unsafe.Subtract` and `add` or `sub` of an offset compute an address in .NET.
- `MemoryMarshal.CreateSpan`, `MemoryMarshal.CreateReadOnlySpan` and the span constructors over a
  reference or a pointer make a span in .NET without reading it.
- `LoadUnsafe` and `StoreUnsafe` at a nonzero element offset access an address that need not lie in
  the range .NET reports as null.
- A store through a null read-only reference faults in the model as an unwritable access.
- A load from a null native method table has no comparison with .NET.

In hand-written Lean, `.throw` reads the stack. The constructor fold emits
`.throw (some raised)` for its checked exception type. Both forms produce `.thrown raised`
for a type named by `ExceptionType`.

In addition to the admitted string constructors, `Exception`, `InvalidOperationException`,
`ArgumentException` and `ArgumentOutOfRangeException` admit a message with a null inner exception.
`ArgumentException` also admits message, parameter name and null inner exception;
`ArgumentOutOfRangeException` admits parameter name, null actual value and message.
The thrown type is independent of the message text, the parameter name and the current UI culture.
Lean checks the declared instance calling convention, return
type and parameter types against the nongeneric constructor. A separate check requires null for
inner exceptions and actual values. Prefix recognition inspects at most four loads.

### Constrained struct calls

The decoder represents `constrained. T` as a no-op at the prefix pc. The adjacent call names the
slot and carries the closed receiver type `T`. Lean checks the link at the call pc against the
implementation selected for that receiver. An unprefixed `callvirt` still requires literal emission.

An adjacent `constrained. T; callvirt` pair supports a concrete, reference-free struct `T` and a
method declared on that struct or a directly implemented interface. `T`, the slot's interface and,
for an interface-level body, every interface of `T` must be declared in the extracted assembly or a
[pinned reference](CLI.md#extract-from-referenced-assemblies), in any combination, so a caller's
struct may implement a slot of a referenced interface. An interface of any other assembly is never
read for dispatch, so a body that needs it is rejected.
Closed sequential generic structs admit direct slots and directly implemented interface slots,
including closed generic interfaces. For a direct slot or an implementation on the struct, the
generic owner must have a value-type head and match the receiver's closed layout identity.
An interface slot uses its full declaring type, including its generic arguments. Dispatch rejects
a slot whose class or interface head gives the same closed identity as the struct receiver.
Implicit implementations must uniquely match the public name and signature; explicit `MethodImpl`
overrides take precedence and retain the closed interface owner as well as the method token.
Slots with [`in` parameters](#in-parameters-of-virtual-members) match only implementations
that carry the same modifier.
Closed generic helpers can use a directly implemented closed interface constraint.
The original managed-reference receiver is passed to the resolved implementation, so mutations
remain visible to the caller without boxing.

A `constrained. T; call` pair dispatches a static virtual interface member, such as an operation
or flag struct selected by a type argument. The slot must be static and virtual on an interface,
possibly generic such as `I<T>`, that the struct `T` implements directly. A closed generic struct
such as `G<uint>` dispatches through the interface its `InterfaceImpl` names, instantiated at its
type arguments, so `struct G<T> : IScale<T>` implements `IScale<uint>`, and the selected
implementation or interface-level body is closed at those arguments. In the runtime's order,
the target is `T`'s explicit `MethodImpl` override, else the unique public static method of `T`
with the slot's name and signature, else the most specific interface-level body. The candidates
for that last step are the slot's own body (a C# `static virtual` member) and every interface
`MethodImpl` of the slot (a derived interface's `static R I.M(...) => ...`) on an interface of
`T`. The winner is the candidate whose interface inherits every other candidate's, so the
deepest derived interface's body is selected, and it may supply the body of a base
`static abstract` slot. Two unrelated interfaces that both override the slot leave no winner,
and a winner that re-abstracts the slot leaves no body; both are rejected, as is an abstract
slot with no implementation. The winner is instantiated at its own closed interface and the
site's method type arguments. A public same-signature method of `T` without a `MethodImpl`
beside a slot body is ambiguous and rejected. Interface-level selection requires every interface
of the receiver, including inherited ones, to be listed on it and declared in an extracted or
pinned assembly, so no candidate is unseen. The slot may be a generic method: the site's method
type arguments must be closed and match its arity, and the selected override or body is
instantiated at them. The call passes no receiver. `callvirt` never dispatches a static slot and
`call` never dispatches an instance slot.

A `constrained. P; call` of the runtime's `INumberBase<P>.CreateTruncating<Q>(Q)`, where `P` and `Q` are integer primitives or `char`, has no managed body.
The call keeps its method without a link and runs the [conversion](#portable-scalar-runtime-helpers) `P.CreateTruncating<Q>` runs.
This is how a generic helper over `T : IBinaryInteger<T>` narrows or widens a character once it is closed over `byte` or `char`.
The prefix must name `P` itself: the same call under another type or with no prefix is refused.
Other generic-math members and floating-point primitives are unsupported.

The Lean certificate resolves the dispatch again from serialized metadata of the pinned
assemblies ([extraction evidence](SOUNDNESS-EVIDENCE.md#independently-checked-extraction-evidence),
[pinned referenced assemblies](SOUNDNESS-EVIDENCE.md#pinned-referenced-assemblies)). A branch
cannot bypass the prefix. Reference receivers, boxing fallbacks, inherited dispatch, instance
default-interface methods, generic instance methods on interfaces and receivers left open after
specialization are unsupported. Unconstrained virtual calls on classes use
[virtual dispatch](SOUNDNESS-EXECUTION.md#virtual-dispatch).

A static Boolean getter used as a compile-time flag selects code the way the JIT does: when a
plain `call` or the resolved target of `constrained. T; call` is static, returns `System.Boolean`
and its own feature certificate shows the same 0 or 1 at every reachable `ret`, the pushed word
feeds the [feature-flow analysis](#runtime-calls-and-simd) and the
block it rules out is emitted as unsupported placeholders, so code there is never translated or
validated. The getter may compute its word from other flag getters, type tests and feature
tests, as in `=> A.IsActive && !B.IsActive` or
`=> TFlag.IsActive || typeof(TFlag) == typeof(Forced)` in a closed generic type; a getter
supplied by a derived interface folds the same way. A method with parameters folds when its word
does not depend on them, as in a false `Flag` guarding
`static bool CanUse(byte* data) => Flag.IsActive && ((nuint)data & 7) == 0`: its certificate
treats every argument as unknown, and the call pops them. The call itself
is still emitted and executed. Lean reads the word from the callee's certificate, which the
callee's own obligation validates. A getter that reads a static field or an untracked value, a
tail call, a call cycle and a call to an imported method leave both edges live.

### Static span tables

`Span<T>` and `ReadOnlySpan<T>` over the eight fixed-width integer types, `nint`, `nuint`,
`char`, `bool`, admitted same-assembly enums, validated reference-free structs and supported
integer Vector128/256/512 types are admitted as by-value parameters and reusable locals.
Length, indexing, slicing and readonly conversion keep the element width and allocation
lifetime. `MemoryMarshal.CreateSpan` and `CreateReadOnlySpan` form views over existing storage.
For a negative length .NET preserves that length, but the checked interpreter stops with
`unsupported` because a span view requires a nonnegative extent. The pointer constructor
`new Span<T>(void*, int)` throws `ArgumentOutOfRangeException` for a negative length.
Forming a view or a reference from one preserves the backing allocation, lifetime and readonly capability.
It allocates nothing, neither reads nor initializes bytes and grants no byte-access authority.
Other writable aliases can still update a readonly view's memory ([arrays, views and bulk memory](SOUNDNESS-RUNTIME.md#arrays-views-and-bulk-memory)).
Slicing checks signed input ranges and permits an empty view at the allocation end.
Ref structs can hold [span fields](SOUNDNESS-RUNTIME.md#span-fields-in-ref-structs) by address.
A struct with one span field can also move by value through `ldloc`, `stloc`, `ldobj`, `newobj`, parameters and returns.
See [span reference parameters](#span-reference-parameters) for `in` and `ref readonly` spans.

Indexing, length, both `Slice` overloads, `IsEmpty`, `GetPinnableReference` and `Empty` keep their
direct call. The same rule applies to conversions from an array to either span type and from
a writable span to a readonly span. Each overload executes its corresponding memory operation.
`Slice` faults when the receiver holds a view of another element width or access than the call's
span type.

Aggregate span widths come from the validated target-specific layout, including vector-field
alignment; vectors use their exact storage width. Indexing yields a checked element reference
for typed loads and stores. Single-reference constructors form one-element views over live
storage, and pointer constructors take an explicit int32 length; both accept primitive, enum,
aggregate and integer-vector elements. Opaque values and numeric addresses cannot fabricate
references.

`Span<T>.Empty` and `ReadOnlySpan<T>.Empty` return a null, zero-length view with the element
width and readonly capability of the span type. Explicit `default` initialization or
reassignment of a span local or homed span parameter decodes `ldloca; initobj` or
`ldarga; initobj` to `initobj` through the home, including resetting a nonempty local. The
initialized type must match the local or parameter, `initobj` must directly follow the address,
and no branch may target it. The reset stores the empty view of the slot's checked element width.
A span local whose aggregate element layout is unresolved has no checked width, so its method
does not decode.

Span `IsEmpty` and `GetPinnableReference` do not read the view's bytes. An empty span's
pinnable reference is null, and readonly views return readonly references.
The decoder keeps supported `MemoryMarshal` calls. The runtime model checks the generic
declaration and closed element types, then derives the memory operation from the method's
layouts. Vector elements must have integer lanes, including the target of a cast.

`MemoryMarshal.GetReference<T>(Span<T>)` returns a writable span's start reference, including
for an empty span. The `ReadOnlySpan<T>` overload returns a reference restricted as `readonly.`
results are, although .NET types it `ref T`: reads and field reads through it succeed and stores
fault as unwritable. An empty readonly view also yields its own validated reference, and a read
through it is checked against the allocation. Static data spans also accept the overload.
`MemoryMarshal.GetArrayDataReference<T>` supports all admitted array elements: an empty array
keeps its data reference, and a null array raises `NullReferenceException`.

Array constructors, implicit array conversions and the array overloads of
`MemoryExtensions.AsSpan` form views over supplied integer, enum, aggregate and integer-vector
arrays. Enum views keep their exact enum identity through locals, slices, calls and returns;
equal-width enums are not interchangeable. The decoder keeps `AsSpan` as a call. Its runtime
model accepts a whole array, a start index, or a
start and length. A null array produces an empty span only for a zero range; an invalid range
raises `ArgumentOutOfRangeException`. Non-array `AsSpan` overloads are unsupported.

`Memory<byte>` and `ReadOnlyMemory<byte>` locals, parameters and returns hold the byte view their
`Span` gives, with the write capability of the memory type; other element types are unsupported.
`Span`, `Length`, `IsEmpty`, both `Slice` overloads, `Empty`, the array constructors and
conversions, the conversion from `Memory<byte>` to `ReadOnlyMemory<byte>` and the byte array
overloads of `MemoryExtensions.AsMemory` keep their call and execute the span operation with the
same bounds: an invalid range raises `ArgumentOutOfRangeException`, and a null array gives the
default memory only for a zero range. Memories over strings or a `MemoryManager<T>` are
unsupported, and so are fields of memory type and a body that stores, passes or returns a memory
where a span is expected, or a span where a memory is.

In-place construction of a span local or homed span parameter is a call on its home: `ldloca` or
`ldarga` of a local or parameter of the constructed type, one local or argument load, `ldnull`
or int32 constant per constructor parameter (at most three), and the exact constructor call,
with no branch to an argument or the call. The call's runtime model builds the view as the
overload's `newobj` model does and stores it in the slot the home names; pointer overloads,
including `ReadOnlySpan<byte>(void*, int)`, view any readable (or writable) bytes the pointer
names under both `newobj` and in-place `call`. The step faults unless the constructor builds spans
of the slot's width and access. The local may be reused or reinitialized; construction faults
remain at the call instruction.

`Array.Fill<T>(T[], T)` and its `(T[], T, int startIndex, int count)` overload support primitive
integers, Boolean, character and integer-backed enums. A null array throws
`ArgumentNullException` before range checks; a negative index or count, or a range outside the
array, throws `ArgumentOutOfRangeException`. Empty ranges, including at the array end, need no
write authority. Reference-bearing, aggregate and vector elements are not supported.

`Array.Empty<T>()` returns an empty array of a primitive integer, Boolean or character element.
The runtime returns one shared array per element type. The model returns a fresh empty array each time, whose identity no admitted operation can tell apart.
`Span<T>.ToArray()` and `ReadOnlySpan<T>.ToArray()` return a fresh array of the span's length that holds a copy of its elements, for the same element types.
The model reads every byte of the span, so each must be readable and initialized. It needs no write authority over the span.
An empty or null span gives an empty array. A length above the array ceiling raises `OutOfMemoryException`, as `newarr` does.
Enum, floating-point, aggregate, vector and reference elements are unsupported for both calls.

The decoder retains span and array bulk calls. The runtime model uses the closed element type
when executing the call. `Span<T>.Clear` initializes the whole view, including aggregate and
vector elements. `Fill` repeats a captured primitive, enum, aggregate or integer-vector value.
A fill rejects unspecified low-lane-only vector values. A filled aggregate or vector snapshot keeps its
initialization mask, so unknown bytes stay uninitialized. Both need write authority but not initialized or
readable destination bytes, access no bytes for an empty span and preserve neighbouring bytes,
including other slices of the same allocation. Readonly views do not admit these members.

`MemoryMarshal.AsBytes` and `Cast<TFrom,TTo>` reinterpret admitted integer, enum, aggregate
and integer-vector spans without copying or reading their bytes. A [static span table](#static-span-tables)
yields a readonly view. The result length is the source byte extent divided by the target
element width, rounded down. A length above `int.MaxValue` raises `OverflowException`.

`CopyTo` and `TryCopyTo` copy from a writable or readonly source span to a writable destination
span of the same element type. They capture the initialized, readable source bytes before
writing, so either overlap direction and exact aliases are supported. A short destination
raises `ArgumentException` or returns false without reading or writing bytes. Empty copies need
no byte access; nonempty copies need write authority and preserve neighbouring bytes.

`MemoryExtensions.SequenceEqual` over two readonly spans of an integer element, which C# also
binds for a writable receiver after converting it, compares the two views' bytes, which for an integer element is
`IEquatable<T>.Equals`. Unequal lengths return false without reading either range, and empty views
compare equal; otherwise both ranges must be initialized and readable. Floating-point elements and
the comparer overloads are not modelled.

`MemoryExtensions.IndexOfAnyExcept<T>(ReadOnlySpan<T>, T)` and its `Span<T>` overload return the index of the first element other than the value, or -1.
`T` is `char`, `sbyte`, `byte`, `short`, `ushort`, `int`, `uint`, `long` or `ulong`, whose equality is the equality of their bytes.
The model reads every byte of the span, so each must be readable and initialized even past the first mismatch.
It needs no write authority and leaves memory unchanged. A null empty span returns -1.
Other element types and the multi-value and `SearchValues` overloads are unsupported.

`MemoryExtensions.Reverse<byte>(Span<byte>)` reverses the bytes of the span in place.
A span of at most one byte is left untouched and needs no access to its storage.
A longer span must be readable, initialized and writable over its whole extent.
Other element types are unsupported.

`MemoryMarshal.Read<T>`, `Write<T>`, `TryRead<T>` and `TryWrite<T>` transfer admitted integer,
aggregate or integer-vector values through byte spans. Short `Read`/`Write` calls raise
`ArgumentOutOfRangeException`. A short `TryRead` writes initialized `default(T)` to its out
reference and returns false; a short `TryWrite` returns false without reading the input value
or modifying memory. Successful transfers preserve snapshot initialization masks and retain
the checked model's bounds, lifetime and authority requirements. `Vector128.Create<byte>` and
`Vector256.Create<byte>` over a `ReadOnlySpan<byte>` retain the call and run the same checked
`Read` of the vector. The table also resolves scalar vector construction, whole-vector
equality and typed `Vector128` / `Vector256` `LoadUnsafe` and `StoreUnsafe` overloads.

A collection-expression property such as `static ReadOnlySpan<uint> Table => [...]` compiles to
`ldtoken <field>; call RuntimeHelpers::CreateSpan<uint>` over a static data field (`ldsflda`
rules, packing 1, 2, 4 or 8, with an RVA that is a multiple of the packing, inside one section's
raw data, in a section whose virtual address and file offset agree modulo 8 so that flat and
mapped loads keep the alignment). The method decoder preserves the RVA field token or address.
The runtime model binds the open field-handle declaration and the closed element type of
`RuntimeHelpers.CreateSpan<T>`. The span covers the whole field and has `size / sizeof(T)`
elements, for any primitive integer `T`. As in CoreCLR, which throws `ArgumentException` for data
misaligned for `T`, `sizeof(T)` must divide the field's packing; otherwise the call is an
`unsupported` fault. Roslyn emits each such field with packing `sizeof(T)` at an 8-byte-aligned
RVA, in a section whose virtual address and file offset are multiples of 512. A caller reads it
as `stloc s; ldloca s; [index;] call get_Item` or `stloc s; ldloca s; call get_Length`: `stloc`
stores the typed span view, `ldloca` pushes a home for the local, and the call reads the view
from the slot as its receiver. `get_Item` faults with
`System.IndexOutOfRangeException` at the call when the index, compared unsigned as in .NET, is
out of range. `MemoryMarshal.GetReference` also accepts these spans. Receiver locals retain typed
span storage for repeated reads and computed indexes.

### Span reference parameters

`in` and `ref readonly` parameters of an admitted `Span<T>` or `ReadOnlySpan<T>` type receive
the referenced view, which the call reads from the caller's span local or parameter when it runs. Callers pass a
span local, span parameter or temporary by address, and callees read the length, index, slice,
copy or forward the reference to another readonly span parameter. The view keeps its element
width, write capability and allocation, so element writes through `in Span<T>` still need write
authority, and expired backing storage faults where the argument is passed
([arrays, views and bulk memory](SOUNDNESS-RUNTIME.md#arrays-views-and-bulk-memory)).

The callee cannot replace the caller's span: `starg` or `ldarga` of the parameter, span
`stobj`, `initobj` or `cpobj` outside the checked local reset, and copies from anything but a
directly loaded span address are rejected. `ref` and `out` span parameters, span references
in locals, returns, fields and imported signatures are unsupported.

A generic specialization keeps its definition's parameter flags and attributes, so a closed
generic helper's `in` and `ref readonly` span parameters follow the same rules, and its `ref`
span parameters are rejected.

### `in` parameters of virtual members

C# encodes an `in` parameter of a virtual, abstract or interface member, and of its explicit
implementations, as `T& modreq(System.Runtime.InteropServices.InAttribute)`. The modifier is
admitted only directly on a by-reference parameter, with a top-level metadata reference whose
namespace is `System.Runtime.InteropServices`, name is `InAttribute` and raw assembly scope is
exactly `System.Runtime`. The parameter behaves as a non-virtual `in` parameter of the same type: an
ordinary reference, or the referenced view for an admitted span type (see
[span reference parameters](#span-reference-parameters)). Selectors, recorded signatures,
specialization keys and constrained-slot matching keep the modifier. A method whose declaring
type also has a modifier-only twin is rejected
([arrays, views and bulk memory](SOUNDNESS-RUNTIME.md#arrays-views-and-bulk-memory)).
`modopt`, other `modreq` types, the modifier on a by-value parameter or inside the reference, and
an `InAttribute` from any other scope are rejected. Imported and exported contract signatures admit
no modifier.

### `ref readonly` returns

C# encodes a `ref readonly` return as `T& modreq(System.Runtime.InteropServices.InAttribute)`, the
modifier of an `in` parameter, which is admitted on a return under the same rules when `T` names no
generic parameter. The method returns the plain reference, as an entry or behind a call; selectors,
recorded signatures and specialization keys keep the modifier. A generic method's open
`ref readonly` return is rejected: call sites substitute around a modifier, so it has no closed
reading, and the span indexers' `!0& modreq(InAttribute)` stays the spelling their models check.
`modopt`, other `modreq` types, the modifier on a by-value return or inside the reference, and an
`InAttribute` from any other scope are rejected with the modified type in the message.

The modifier is a compile-time contract the CLR does not enforce, so a caller's store through the
returned reference is an ordinary by-reference write, and the model runs it as one.

### `init` accessors

C# marks an `init` accessor by returning
`System.Void modreq(System.Runtime.CompilerServices.IsExternalInit)`, and the accessor runs as
the void method it is, as an entry or behind a call. The modifier is admitted only directly on
`System.Void`. The extractor requires a top-level metadata type whose namespace is
`System.Runtime.CompilerServices` and name is `IsExternalInit`, from any assembly. A library
that declares its own marker for an older framework is admitted too.
Selectors, recorded entries and the Lean signature string keep the modifier; a method whose
declaring type also has a modifier-only twin is rejected
([arrays, views and bulk memory](SOUNDNESS-RUNTIME.md#arrays-views-and-bulk-memory)).
`modopt`, other `modreq` types, an `IsExternalInit` in another namespace and the modifier on a
value-returning method or a parameter are rejected with the modified type in the message. An
`init` accessor cannot be exported, since contract exports are static methods.

### Static readonly values

A `static readonly` field on a class or struct in the selected assembly or a pinned reference is
read as a fixed value when its static constructor stores it exactly once and the type is named by
`--assume-initialized`. Each initializer is read in the field's own assembly, so "same-assembly"
below means the assembly that declares the field. The admitted
initializers are a checked helper call, a copy of an earlier field, a direct integer literal and
a direct struct construction, described in that order below.

`public static readonly Word256 One = 1ul;` compiles to
`ldc.i4.1; conv.i8; call op_Implicit(ulong); stsfld One` in the static constructor. For a reachable
`ldsfld`, the method decoder matches the typed descriptor at the instruction index against the
static field operand. The resulting `.ldsfld field` pushes the aggregate bytes recorded for that
field. The static constructor must store the field exactly once,
unconditionally (no control flow before the store and no branch back to it). A helper-call
initializer uses a same-assembly static call whose arguments are integer constants (`ldc.i4*`,
`ldc.i8` with `conv.i4`/`conv.u4`/`conv.i8`/`conv.u8`/`conv.i`/`conv.u`). A field may instead
copy (`ldsfld G; stsfld F`) such a field stored earlier, as in `MinValue = Zero`. The called
method and its callees become part of the extracted program and must not access static fields.
The static site records the call, and the extraction certificate reruns it in the checked
interpreter;
`Extracted.translation_valid` fails unless the result is exactly the descriptor's bytes.

Primitive integer fields (including Boolean, Char and 64-bit native integers) and same-assembly
integer enums also admit a direct integer literal, optionally widened with the supported integer
conversions. They may instead use the same checked helper-call initializer or copy an earlier
field of the same type. Loads truncate to the declared storage width and sign-extend signed
8-/16-bit fields, and Lean binds the load width and signedness to the raw field type. Mutable
fields, address-taking during initialization, repeated stores and conditional initialization
are rejected.

Direct `new T(integer constants)` initialization is also admitted for same-assembly
reference-free structs, including closed generic structs stored on nongeneric declaring types.
Closed constructors use the ordinary checked generic specialization. How Lean checks each stored
value, and what the initialization assumption covers, is in
[static storage](SOUNDNESS-RUNTIME.md#static-storage).

For an admitted readonly field, the decoder binds `ldsflda` to the field and its descriptor.
Repeated accesses share one immutable allocation, as they do for RVA data. Distinct fields have
separate storage even when their bytes agree. Supported helpers and instance methods can use the
reference. Checked writes through it fail, including writes through `Unsafe.AsRef`.

Extraction requires the declaring type's initialization assumption and one of the supported
aggregate initializer forms. A second store, a store outside the static constructor, or taking
the field's address during initialization prevents extraction. Extraction rejects a reachable
store, the method decoder refuses a method that has one, and the interpreter reports an
unsupported store if one occurs in a hand-built method.

#### Unknown readonly values

An integer, Boolean, Char or enum field that passes the same store checks, but whose stored value
comes from code extraction does not evaluate (such as a hash seed drawn from
`RandomNumberGenerator`), is admitted as fixed but unknown. Its static site has
`opaqueValue := true`, no initializer and zero placeholder bytes that give only the width.
`StaticValuesValid` requires exactly that shape
([static storage](SOUNDNESS-RUNTIME.md#static-storage)).
`ldsfld` reads the field from the caller's static binding for its identity, with the field's
width and signedness, and faults as `unsupported` when the caller's memory has no binding. The
placeholder is never read, so a proof about the method holds for whatever value the binding
holds and cannot fix a particular one. `Memory.boundStatics` in
[StaticBindings.lean](../CIL/Safety/StaticBindings.lean) builds caller memory that binds chosen
values; [OpaqueSeeds.lean](../Examples/Proofs/OpaqueSeeds.lean) proves a seeded hash for every
pair of seeds. Symbolic values stop evaluation, so such proofs use `with_unfolding_all rfl` or
stepping rather than plain `rfl` evaluation. `ldsflda` of an unknown field is rejected, as are
aggregate fields whose value cannot be computed. Each such field is listed in
`opaqueStaticValues`.

#### Closed generic singleton getters

A parameterless static getter on a nongeneric class may load its own private readonly field and immediately return it.
The field and return type must name the same fieldless local class closed over one local reference-free struct.
The initializer must directly construct that exact class and store the result once.
The [static storage checks](SOUNDNESS-RUNTIME.md#static-storage) apply even with `--assume-initialized`.
The owner must be a class the model admits as an [instance type](SOUNDNESS-RUNTIME.md#class-instances), so it has no finalizer, and the struct has no span fields.
Only the getter itself is admitted, as the extracted method: extracting a caller of it is rejected, because a caller's scalar flow has no kind for the returned object.
Generic getters, addresses, arbitrary uses of the field and other generic class returns remain unsupported.

Import `CIL.Safety.StaticBindings` to prepare a caller for such a getter.
For a getter extracted as `method0`, use `CIL.Safety.Memory.boundStaticSingletons (Extracted.method0.staticSites.map Prod.snd)`.
For several getters, pass one descriptor per distinct field to a single call and thread the returned memory through the invocations.
Each immutable slot points to a different live object of the exact closed class.
An unbound, null, mistyped or aliased object fails the load.

#### Readonly primitive arrays

A private (or, in a single-module assembly without `InternalsVisibleTo`, internal) `static
readonly` field of type `T[]`, where `T` is an integer, Boolean or `char`, is admitted when its
static constructor stores `new T[n]` for a constant `n`, either filled only by
`RuntimeHelpers.InitializeArray` from field data of exactly `n` elements or by stores of constant
elements, and does not otherwise load the field. Its module may declare no `[UnsafeAccessor]`
method and no method that takes its address, and every other load must reach, in straight-line
code, the array operand of `ldlen` or `ldelem` or the array parameter of a `ReadOnlySpan<T>`
conversion or constructor. A direct `stelem` outside constructors is also allowed when its
width matches the element. In that case the field needs a caller binding as described below.

For fixed contents the static site has `array := some element`, no scalar initializer,
the bytes of every element and `arrayInitializer`: the constructor's `ldc`, `newarr`, `dup` and
element-store instructions, and the field data `InitializeArray` copies. `StaticValuesValid`
reruns those instructions from empty memory and requires the resulting array, or the field data,
to hold exactly the bytes. `ldsfld` pushes an array view of the field's immutable storage,
allocated on first use, so `ldlen`, `ldelem` and spans over it read the stored elements; `stelem`
through it faults. `ldsflda` of an array field is rejected. The report names each such field with
the assumption that its elements keep their initial values.

If a method writes an element, the field appears in `opaqueStaticValues`. The static slot
holds the reference to a heap array. A proof must establish its identity, length and current
contents at the call. The constructor's contents are sufficient only if no intervening write
has changed them. `Memory.boundStaticArrays` binds each listed field to a distinct writable
array of the supplied bytes. A load without a binding faults.

A `[ThreadStatic]` field is rejected on load, and `stsfld` remains rejected for every field but the folded store of a [cached delegate](SOUNDNESS-RUNTIME.md#cached-delegates).

## Runtime calls and SIMD

Hardware intrinsics keep their CIL `call`. The runtime model table selects the operation and
argument count from the closed method reference. The decoder checks the open declaration,
external target and feature profile before admitting the call. [SIMD](SIMD.md) lists the admitted vector and hardware-intrinsic overloads with
their element types and profile requirements, and links the extractor sources that define them.
The portable bitwise and equality forms admit no floating-point equality and no observation of
[unspecified lanes](SOUNDNESS-RUNTIME.md#unspecified-vector-lanes).
Supporting one overload or CPU feature does not mean the entire API is supported.

Reachable same-assembly generic methods are specialized for supported primitive, enum,
reference-free aggregate and vector type arguments. Specialization substitutes types in the
original CIL parameters, locals, type operands and nested generic calls; it does not replace
method bodies with functional summaries. Repeated uses share a specialization, and different
type arguments get separate bodies. Extraction rejects more than 256 distinct specializations.

Select a non-generic entry method whose compiled calls supply the concrete type arguments, or
close a generic entry with `--type-argument`: a primitive integer, or a non-generic value type
of the selected module that specialization then validates like any other argument. Typed
contract imports admit only primitive integer arguments, since they bind across assemblies.
Static calls on closed same-assembly generic declaring types support nested owners and combined
owner/method type arguments. Closed same-assembly sequential generic structs admit reference-free
storage, field accesses, direct instance methods and constructors after substituting their
owner arguments. Every specialized body's instructions undergo the normal validation.
A specialized body returns a value of exactly its substituted return kind.
As in a non-generic method, a null literal may also be the result of a class, array or method-table return.

A [cached delegate](SOUNDNESS-RUNTIME.md#cached-delegates) for `string.Create` may belong to a generic class.
All accesses in the sequence must name one instantiation, and the callback method itself must be non-generic.
For `SpanAction<char, State<T>>`, specialization resolves the layout of `State<T>` in both the delegate type and the constructor's declaring type.

Generic methods and generic struct owners admit a closed same-assembly interface constraint
when the concrete struct directly declares that exact interface. Generic methods, including
static methods of generic interfaces, also admit an interface constraint naming their own type
parameters, such as `where T : struct, I<T>`: the certificate closes it at each instantiation's
arguments and requires the struct to declare the closed interface directly. Dispatch follows the
[constrained struct-call rules](#constrained-struct-calls). Unconstrained parameters and admitted
value-type, default-constructor and unmanaged constraints support the reference-free value
types above.
A constraint `IBinaryInteger<T>` or `INumberBase<T>` of the runtime, closed over `T` itself, holds when `T` is an integer primitive or `char`.
[`CreateTruncating`](#constrained-struct-calls) is the supported generic-math member.

Explicit/auto generic layouts, reference-containing instantiations, reference constraints,
open interface constraints on generic struct owners, inherited interface matching, boxing and
general runtime dispatch are unsupported. Runtime members called on a type built from the
helper's own type parameters, such as `ReadOnlySpan<T>.Length`, `Slice` or its indexer in a
generic method or on a generic (including nested) owner, are admitted: the open call target
spells the owner with ECMA-335 parameter positions (`ReadOnlySpan`1<!!0>`, `<!0>`), and the
certificate substitutes that owner segment of the identity, and nothing else, exactly as the
runtime instantiates it. Owner arguments must be primitive, enum, aggregate or integer-vector
types with ASCII names. Generic runtime methods such as `MemoryMarshal.GetReference<T>` keep one
identity and are checked.

`Unsafe.SizeOf<T>()`, the managed-reference `Unsafe.Add<T>` overloads with `int`, `nint` or
`nuint` offsets, and the pointer `Unsafe.Add<T>(void*, int)`/`Unsafe.Subtract<T>(void*, int)`
overloads use validated layouts for supported integer primitives, enums, reference-free structs
and supported Vector128/256/512 types. Sizes include managed packing and padding; offsets scale
by that size and wrap at the validated native width. Forming the resulting reference checks
allocation identity, lifetime and bounds, including admitted one-past positions, and grants no
read or write permission; an offset from a readonly reference stays readonly, so stores through
it fault ([pointer element offsets](SOUNDNESS-RUNTIME.md#pointer-element-offsets)). Classes,
pointer/byref type arguments and unsupported layouts fail extraction. A call of `Unsafe.SizeOf<T>()`
keeps its `call`, which pushes the size the runtime model table reads from the element's checked
shape, as `sizeof` does.

`Unsafe.SkipInit<T>(out T)` admits the same storage types. It validates the managed reference
and leaves memory, initialization flags and access permissions unchanged, so reads of the output
still require initialized bytes. A call keeps its `call`, which runs the model the runtime model
table gives its exact closed reference.

`Unsafe.NullRef<T>()` and `Unsafe.IsNullRef<T>(ref readonly T)` keep their calls. Their models
require recognized storage for `T` and exclude byref storage. `NullRef` pushes the model's null managed reference, which a
byref local or argument can hold like any other reference. `IsNullRef` returns
1 for it and 0 for every other reference, live or not, without accessing memory.
Every load, store, copy, initialization or field access of one or more
bytes through null faults with `nullDereference`, and no address is formed from it; zero-length
block operations access nothing. A catch of `NullReferenceException` takes the null dereference of
a [listed access](#accesses-through-a-null-reference). The model table binds the open declaration and external target of each call.

Reference `add` admits either operand order, matching the
[.NET 11 importer](https://github.com/dotnet/runtime/blob/v11.0.0/src/coreclr/jit/importer.cpp#L5387-L5402);
see its table row. Reference sums, ordinary int64 offsets and reversed reference subtraction are
unsupported.

The runtime allowlist also includes specific `Unsafe.AsRef`, `Unsafe.As`, `Unsafe.BitCast`,
`MemoryMarshal.GetReference` and span constructor signatures. These signatures are narrow
translations into reference, memory or vector operations; they do not make those classes
supported as a whole.

Managed byte-reference and pointer `Unsafe.ReadUnaligned<T>` and `WriteUnaligned<T>` support
admitted integer storage, aggregates without span fields and integer-vector storage. The calls
run typed load and store models with byte alignment, keeping bounds, lifetime, access authority
and snapshot initialization masks. Readonly source references are accepted; writes require writable references and byte
authority. Pointer overloads require allocation-relative references, not numeric addresses.
`Unsafe.Read<T>(void*)` and `Write<T>(void*, T)` reuse those checked transfers after an alignment
check. Primitive integers require their storage width; aggregates require their computed layout
alignment, including packing. Integer vectors conservatively require alignment to their full byte
width. This subset can reject vector addresses that a particular runtime accepts; the unaligned
overloads remain available. Alignment checks do not repeat the per-byte authority scan.
Each transfer keeps its call. The decoder emits an opcode-tagged hole when the closed signature,
open declaration, external target or element layout fails to resolve.
The checked interpreter runs `Unsafe.As<TFrom,TTo>(ref TFrom)` and both `Unsafe.AsRef<T>`
overloads as reference formation. They preserve the address, lifetime and access authority.
`As` requires field or vector storage for both type arguments. The extractor rejects a span,
array, class, byref, pointer or type variable as a type argument of `As` or `AsRef`, and the
decoder emits the call hole for an `As` site whose arguments lack that storage.
Both `AsRef` overloads keep their call. Each checks its own external target and open declaration
and accepts field or vector storage for its element.

`Unsafe.BitCast<TFrom,TTo>` is admitted between equal-size validated unmanaged aggregates (a struct
with [span fields](SOUNDNESS-RUNTIME.md#span-fields-in-ref-structs) has no byte value) and
`Vector128`/`Vector256`/`Vector512` values with `byte`, `int`, `uint`, `long` or `ulong`
elements, including struct/struct and vector/vector pairs of equal size under any profile.
The Byte-to-Boolean overload accepts 0 and 1 and rejects other representations. Snapshots keep their
initialization flags through the cast
([arrays, views and bulk memory](SOUNDNESS-RUNTIME.md#arrays-views-and-bulk-memory)), so numeric
reads and vector arithmetic cannot consume unknown bytes of a partially initialized result.

`CIL.Safety.ValueBitCasts` supplies byte/vector round-trip lemmas and
`bitcastValue_preserves_snapshot`; `CIL.Safety.SnapshotMemory` supplies checked snapshot
write/readback facts. Access witnesses in `AccessAlignment` distinguish initialized reads/writes
from snapshot copies, which preserve flags instead of asserting initialization.

Reachability is evaluated under the chosen feature profile, and instructions it excludes are
emitted as unsupported placeholders
([feature getters and profiles](SIMD.md#feature-getters-profiles-and-execution-restrictions)).
Execution that reaches a placeholder fails.

Hardware feature getters keep their call and read the selected profile through a runtime model.
The calls to `IntPtr.Size`, `UIntPtr.Size` and `System.Environment.Is64BitProcess` run constant
models returning `8`, `8` and `true` ([runtime assumptions](SOUNDNESS-RUNTIME.md#runtime-assumptions)).
The decoder emits the word 1 for the exact System.Runtime Boolean field
`BitConverter.IsLittleEndian` when the profile is little-endian. Every valid profile is
little-endian. The extractor checks the exact System.Runtime field and that it is
`static readonly`, and rejects same-named types and fields from other assemblies and other
`BitConverter` fields. A getter binds its open declaration, closed signature and external target.
The field certificate binds the raw owner, name, type and static load to the emitted value. The
body check compares the operand's name with the name of the field row its token identifies.

The reference-content query keeps its call. Its model returns zero for checked reference-free
elements, including an aggregate whose identity matches its layout index. These constants
feed the feature-flow analysis. Known int32 words propagate through bitwise
operations and `ceq`, `cgt`, `cgt.un`, `clt` and `clt.un`.
Single-condition branches and all short/long signed or unsigned comparison branches select an
edge when their operands are known. Unknown operands, including native and int64 values, keep
both edges; joins and backedges discard conflicting constants. A known int32 switch selector
chooses its indexed arm, or falls through when its unsigned value is out of range. Unknown
selectors retain every successor. Every encoded branch or switch target remains bounds-checked
and must enter a folded sequence or tail transfer at its start, even when unselected.
The raw decoder checks all encoded targets before applying a fold. An edge into a folded
throw after its head leaves the raw `throw` as an opcode-tagged hole.

`RuntimeHelpers.IsReferenceOrContainsReferences<T>()` produces `false` for supported primitive
integer, Boolean, character, integer-enum and integer-vector types and for reference-free
aggregate layouts, including padded and closed generic ones, and feeds the same branch analysis.
A validated byref-like aggregate without reference, byref or span fields is admitted; classes,
arrays, spans, structs with span fields, byref/pointer arguments and unsupported storage are
rejected. What the query does and
does not establish is in [runtime assumptions](SOUNDNESS-RUNTIME.md#runtime-assumptions).

`RuntimeHelpers.TryEnsureSufficientExecutionStack()` pushes the next caller-supplied answer,
`1` or `0`, since the model has no stack depth. See
[runtime assumptions](SOUNDNESS-RUNTIME.md#runtime-assumptions).

## Implementation sources

The implementation this inventory describes is:

- The extractor checks each reachable CIL instruction against its operands and rejects unsupported
  opcodes before emission. [Instruction admission](../Extractor/InstructionAdmission.cs) and
  [operand checks](../Extractor/InstructionOperands.cs).
- Proof outlines read original CIL instructions, branch targets and bound call operands.
  [Outline instruction checks](../Extractor/OutlineInstructions.cs).
- [MetadataValidation.cs](../Extractor/MetadataValidation.cs),
  [Reachability.cs](../Extractor/Reachability.cs) and [StaticData.cs](../Extractor/StaticData.cs):
  type, call, control-flow and static-data restrictions.
- [Semantics.lean](../CIL/Semantics.lean): scalar operand cases and conversions.
- [Execution.lean](../CIL/Safety/Execution.lean), [Frames.lean](../CIL/Safety/Frames.lean),
  [InstructionMemory.lean](../CIL/Safety/InstructionMemory.lean) and
  [StaticMemory.lean](../CIL/Safety/StaticMemory.lean): checked execution, local storage and
  memory behaviour.

See [validation](VALIDATION.md) for the suites that test it and [soundness](SOUNDNESS.md) for
the runtime assumptions and trusted base.

## Portable scalar runtime helpers

The helpers in the table below are exact `call` signatures and add no CIL opcodes. They work with
every admitted hardware profile.

| Runtime type | Supported methods and overloads | Semantics |
| --- | --- | --- |
| `System.Numerics.BitOperations` | `RotateLeft` / `RotateRight` on `uint`, `ulong` or `nuint`, with `int` count | Circular rotation, count modulo 32/64, including negative counts |
| Primitive integer types | Static `RotateLeft` / `RotateRight` on `int`, `uint`, `long`, `ulong`, `nint` or `nuint`, with `int` count | The same 32/64-bit rotation semantics, including signed inputs and negative counts |
| `System.Byte`, `System.UInt16` | Static `RotateLeft` / `RotateRight`, with `int` count | Input truncates to 8/16 bits; count is modulo the width, including negative counts; result is zero-extended to `i32`. |
| `System.Numerics.BitOperations` | `PopCount`, `LeadingZeroCount`, `TrailingZeroCount` on `uint`, `ulong` or `nuint`; `TrailingZeroCount` also on `int`, `long` or `nint` | `int` result; zero has 32/64 leading/trailing zeros. A signed operand counts the zeros of its two's-complement bits. |
| `System.Int32`, `System.UInt32`, `System.Int64`, `System.UInt64`, `System.IntPtr`, `System.UIntPtr` | Static `PopCount`, `LeadingZeroCount`, `TrailingZeroCount` | Result retains the input's integer type; zero has 32/64 leading/trailing zeros. Native integers use the validated 64-bit target. |
| `System.Byte`, `System.SByte`, `System.UInt16`, `System.Int16` | Static `PopCount`, `LeadingZeroCount`, `TrailingZeroCount` | Input truncates to the declared width; count results retain the input type and use `i32` stack values. Zero has 8/16 leading/trailing zeros. |
| `System.Byte`, `System.UInt16` | Static `Log2` | Input truncates to the declared width; result retains the input type, represented on the CIL stack as `i32`. |
| `System.Numerics.BitOperations` | `IsPow2` on `int`, `uint`, `long`, `ulong`, `nint` or `nuint` | True for positive powers of two; false for zero and signed negative values |
| Primitive integer types | Static `IsPow2` on `sbyte`, `byte`, `short`, `ushort`, `int`, `uint`, `long`, `ulong`, `nint` or `nuint` | The same signedness-aware power-of-two test, returning `bool`; narrow arguments truncate before interpreting the sign bit. |
| `System.Numerics.BitOperations` | `Log2` on `uint`, `ulong` or `nuint` | Floor base-two logarithm as `int`; zero input returns zero |
| `System.UInt32`, `System.UInt64`, `System.UIntPtr` | Static `Log2` | Floor base-two logarithm in the input's integer type; zero input returns zero. |
| `System.Numerics.BitOperations` | `RoundUpToPowerOf2` on `uint`, `ulong` or `nuint` | Least power of two at least the input; zero for zero input or overflow |
| `System.Buffers.Binary.BinaryPrimitives` | `ReverseEndianness` on `sbyte`, `byte`, `short`, `ushort`, `int`, `uint`, `long`, `ulong`, `nint` or `nuint` | Reverse bytes within the value; preserve signed return conventions; byte/sbyte are identity operations |
| Primitive integer types | Static generic `CreateTruncating<TOther>` on `sbyte`, `byte`, `short`, `ushort`, `int`, `uint`, `long`, `ulong`, `nint` or `nuint`, instantiated at one of the same types or `char` | The unchecked C# cast: the source value, read at its width and signedness, modulo `2^n` for the target's width `n`. `char` is a 16-bit unsigned integer. A narrow result is sign- or zero-extended to `i32` by the target's signedness; `CIL.createTruncating_word64` states that between 64-bit types the bits are kept. |
| `System.Numerics.INumberBase<TSelf>` | `CreateTruncating<TOther>` under `constrained. TSelf`, where `TSelf` and `TOther` are among the same types or `char` | The conversion `TSelf.CreateTruncating<TOther>` runs, as in the row above. `char` implements the member explicitly, so this is its only form. |
| `System.ArgumentNullException` | `ThrowIfNull(object, string)` | The call runs a checked guard that raises `ArgumentNullException` for a null argument and otherwise pops both operands; the parameter name is never read |
| `System.ArgumentOutOfRangeException` | `ThrowIfZero`, `ThrowIfNegative`, `ThrowIfNegativeOrZero`, `ThrowIfEqual`, `ThrowIfNotEqual`, `ThrowIfGreaterThan`, `ThrowIfGreaterThanOrEqual`, `ThrowIfLessThan`, `ThrowIfLessThanOrEqual` on `sbyte`, `byte`, `short`, `ushort`, `int`, `uint`, `long`, `ulong`, `nint` or `nuint` | The call runs a checked guard that raises `ArgumentOutOfRangeException` exactly when the integer test holds, comparing unsigned types as unsigned, and otherwise pops its operands; see [argument guards](SOUNDNESS-RUNTIME.md#argument-guards) |
| Primitive integer types | Instance `CompareTo(T)` on `sbyte`, `byte`, `short`, `ushort`, `int`, `uint`, `long` or `ulong` | The receiver is read through its reference; the narrow types return the difference of the values and the wide types -1, 0 or 1; see [primitive comparison](SOUNDNESS-RUNTIME.md#primitive-comparison) |
| `Nullable<T>` over an integer or `bool` | `get_HasValue`, `get_Value`, `GetValueOrDefault()`, `GetValueOrDefault(T)`, and `.ctor(T)` under `call` or `newobj` | The receiver is read through its reference; an empty `Value` throws `InvalidOperationException`; see [nullable integers](SOUNDNESS-RUNTIME.md#nullable-integers) |

Signed 8/16-bit rotations and primitive signed `Log2` are unsupported. A call of a `BitOperations`
helper, of the same helper on an integer type or of `ReverseEndianness` keeps its `call`, which runs
the scalar intrinsic the runtime model table gives its method reference.

`System.Math.Min`, `Max` and `Clamp` support signed and unsigned 8-, 16-, 32-, 64-bit and native
integers. `Abs` and `Sign` support the signed types; `Sign` returns an `int`. `Abs` of the
signed minimum produces an arithmetic overflow fault. `Clamp` with a lower bound greater than
its upper bound produces an invalid-bounds fault. A typed catch can take the overflow, as
[Throws](#throws) describes, and reaching one with invalid bounds makes the outcome unsupported.

The corresponding static `Min`, `Max` and `Clamp` methods on `sbyte`, `byte`, `short`,
`ushort`, `int`, `uint`, `long`, `ulong`, `nint` and `nuint` use the same operations.
Signed types also admit `Abs` and `Sign`, with the same overflow behavior and `int` sign result.
A call of any of these helpers keeps its `call`, which runs the scalar intrinsic the runtime model
table gives its method reference.

The decoder keeps the calls to `System.Math.BigMul` and `System.Math.DivRem` on each profile.
The runtime table selects the overload using the closed signature and binds the raw MemberRef
name, declaration and external target. An unmatched overload at a reachable call prevents admission.

`System.Math.BigMul(ulong, ulong, out ulong)` returns the high 64 bits of the unsigned product
and writes the low 64 bits through the checked output reference. The destination must be live,
in bounds and writable; its previous bytes need not be initialized. `CIL.Safety.bigMul64_succeeds`
exposes the exact result, low-word readback, allocation preservation and preservation of cells
outside the output's eight bytes.
`Math.BigMul(long, long, out long)` writes the same low word and returns the signed high word
`CIL.WideMultiply.signedHigh64`; `signedHigh64_decomposition` proves that the high word's signed
value times `2^64` plus the low word's unsigned value is the exact `Int` product, and
`CIL.Safety.bigMul64_signed_succeeds` gives the same memory guarantees as the unsigned overload.
`Math.BigMul(int, int)` and `Math.BigMul(uint, uint)` return the exact product as a `long` or
`ulong` stack value; they never fault.

`System.Math.DivRem(T, T)` returns `(T Quotient, T Remainder)` for `sbyte`, `byte`, `short`,
`ushort`, `int`, `uint`, `long`, `ulong`, `nint` and `nuint`. The result is an aggregate with
Item1 at offset 0 and Item2 at the element width. Extraction requires the recomputed equal-width
`ValueTuple<T, T>` layout to match that shape. `Math.DivRem(int, int, out int)` and
`Math.DivRem(long, long, out long)` push the quotient and store the remainder through the
checked output reference. The quotient is the CIL `div` of the operands and the remainder is
`left - quotient * right` with wrapping. A zero
divisor raises `DivideByZeroException` and, for `int`, `long` and `nint`, `MinValue / -1` raises
`OverflowException`, both before any output store. The narrow overloads divide in `int` and
truncate, so `sbyte.MinValue / -1` and `short.MinValue / -1` return the wrapped quotient
`MinValue` and remainder 0 rather than faulting. `CIL.divRemBits_signed`,
`divRemBits_unsigned` and `divRemBits_narrow_signed` state the exact quotient and remainder,
and `divRemBits_zero` and `divRemBits_overflow` the faults.

Native-width overloads use the validated 64-bit target. `Math.BigMul(long, long)` returns its
exact product as an [`Int128`](#int128).
`CreateTruncating` supports primitive integer types and `char`.
`UInt128` `BigMul`, `long.CreateTruncating<Int128>` and other unlisted overloads are unsupported.
The extractor validates the exact .NET 11 runtime assembly identity, declaring type, static
calling convention and signature. Correspondence to the runtime's implementation is an assumption.
See
[portable bit helpers](SOUNDNESS-RUNTIME.md#portable-bit-helpers).

`BinaryPrimitives.Read{Int,UInt}{16,32,64}{Little,Big}Endian`, their `TryRead` forms,
native-width `IntPtr`/`UIntPtr` counterparts, `Write` forms and `TryWrite` forms, 64 exact
signatures in all, keep the call and run its memory model on a checked byte span. Reads sign- or zero-extend according to the
named integer type after applying byte order, and writes store exactly that width. Short
ordinary transfers raise `ArgumentOutOfRangeException`; short try-reads write zero to the output
and return false, and short try-writes return false without modifying memory
([arrays, views and bulk memory](SOUNDNESS-RUNTIME.md#arrays-views-and-bulk-memory)).
Floating-point and 128-bit span overloads are not admitted.

### Int128

`System.Int128` is admitted as a parameter, local, return and evaluation stack value, held as the
`v128` of its 16 little-endian bytes, which is how the runtime stores it on every admitted
profile. It shares the storage of a 128-bit vector but has no layout, so `sizeof`, `cpobj`,
`initobj`, `ldobj` and `stobj` of it, the `Unsafe` helpers on it, and `Int128` fields, arrays, spans and pointers, are rejected. The modelled calls are, from the pinned .NET runtime source:

| Call | Result |
| --- | --- |
| `Math.BigMul(long, long)` | the exact signed product |
| `+`, `-` (`op_Addition`, `op_Subtraction`) | the sum or difference modulo `2^128` |
| `>>` (`op_RightShift(Int128, int)`) | an arithmetic shift by the count masked to 7 bits |
| explicit conversion to `long` | the low 64 bits |
| implicit conversion from `long` | sign extension |

Each runs the `Int128` scalar intrinsic of `CIL.WideInteger`. Other `Int128` members, checked
operators and `UInt128` are unsupported.

### Vector storage and fields

`sizeof`, `initobj`, `ldobj`, `stobj` and `cpobj` admit `Vector128<T>`, `Vector256<T>`
and `Vector512<T>` for `byte`, `int`, `uint`, `long` and `ulong`. Exact type-token
checks bind each operation to its storage width. Loads, stores, parameters and returns
retain initialization masks; using unknown lanes as numeric values is rejected.
`cpobj` requires initialized source bytes even when the token names a vector.

Instance fields support `Vector128<T>` and `Vector256<T>` for `byte`, `int`, `uint`, `long` and
`ulong`. The owner must have a validated, reference-free sequential or explicit layout. Other
vector element types and 512-bit fields are rejected, and auto-layout tuples do not admit vector
fields. Layout computation uses CoreCLR's default packing limit of 64 bytes. `Vector128<T>` has
natural field alignment 16, and `Vector256<T>` has 32 under x64 profiles and 16 under ARM64
profiles; explicit packing caps these values. The checked method profile selects the layout in
both the extractor and the Lean certificate. A scalar profile selects no target architecture, so
it must use an explicit packing limit of at most 16 for `Vector256<T>` fields. Field widths come
from the vector type, and Lean recomputes each field offset
([extraction evidence](SOUNDNESS-EVIDENCE.md#independently-checked-extraction-evidence)).

Field reads and writes use the ordinary byte-aligned access rule, so a packed field does not
require vector-width alignment. Checked accesses keep allocation bounds and initialization
masks. `Unsafe.As` can expose these fields through an admitted struct reference without changing
its address or access bounds.
