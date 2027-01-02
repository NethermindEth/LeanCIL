# Execution model and preservation guarantees

<!-- audience: maintainers -->

## Definitions and proved properties

`CIL.Safety.run` and `CIL.Safety.invoke` execute methods over allocation-aware memory.
Value-only instructions delegate to `CIL.step`. Memory operations and frame transitions use
checked rules; unknown instructions cannot fall through to unchecked accesses.

A successful run can catch a runtime exception and return normally. An `unsupported` fault
without a raised exception stops execution even inside a protected region. Refutation requires
a settled outcome (`Settled`), so this fault cannot refute a contract. When the fault carries
a raised object, `recover` checks for a matching handler even if the fault tag is `unsupported`.

Under the stated initial premises, the library proves well-formedness, allocation extension,
live values, frame ownership and expiry, caller-memory preservation and static-world consistency.
`InvocationCertificate` packages these properties with execution. Valid initial storage,
references and authority are caller obligations.

| Claim | Required evidence | Limit |
| --- | --- | --- |
| Total correctness | `Ensures`: precondition, terminating checked invocation, postcondition | A concrete-input theorem is not universal correctness. |
| Loop termination | Invariant preservation, decreasing natural measure, checked iteration segments | Control-flow validation and fuel exhaustion do not prove termination. |
| Helper composition | Proved `MethodContract` or `OutcomeContract`, with its premises satisfied | Existential helper fuel does not eliminate contract obligations. |
| Named exception | Actual `.thrown E` or `.thrownClass identity` execution, or the explicit `RaisesCLR` mapping | Unsupported instructions, invalid state, fuel exhaustion and general memory faults are not witnesses. |
| Buffer contents | Checked write/readback, sequence predicates and confinement | Readability and write authority are separate. |

`RaisesCLR` and `OutcomeContract.HoldsCLR` also name arithmetic overflow and divide-by-zero.
Typed catch and finally clauses run in the checked model, which unwinds a fault through the
enclosing clauses of each frame innermost first, as [Throws](OPCODES.md#throws) describes. Filter
and fault clauses are refused at extraction. A typed catch also takes an arithmetic overflow, a
zero divisor and an access through a null managed pointer, for which the runtime makes the
exception; see [fault exceptions](SOUNDNESS-RUNTIME.md#fault-exceptions). A folded
`throw new E(...)` raises a named fault without an exception object, which a typed catch does not
take; an operand-free `throw` gives the catch the object it throws. A
construction bound to its CoreLib constructor is not folded, so its `throw` raises the object the
constructor builds; see [bound constructors](SOUNDNESS-EVIDENCE.md#folded-instruction-patterns).
Outcome loop rules require preservation and decrease only for continuing iterations; exits must
establish the specified normal or exceptional outcome from the initial state.

[`RunVisits`](PROOFS-CONTRACTS.md#reuse-framework-contracts) includes memory observed on entry to
a handler, even if the run later faults or exhausts fuel. After a call or construction faults, the
caller handles the exception in the memory left after the child's frame unwinds. A typed catch
can allocate an exception object there. The proofs of well-formedness,
[caller allocation preservation](../CIL/Safety/ExecutionLifetime.lean) and
[static world validity](../CIL/Safety/ExecutionStaticWorld.lean) apply at these observations under
their respective initial conditions.

[`Memory.Equivalent`](../CIL/Safety/MemoryEquivalence.lean) permits different lists of views
when they give identical read and write permissions and all other memory fields agree.
With the same program, fuel and frame inputs, `Memory.Equivalent.run` and
`Memory.Equivalent.invoke` give the same located fault or the same values with equivalent
final memory. The proof follows `OutcomeTrace` through a child's unwinding, exception object
allocation, handler entry and any pending raise at `endfinally`.
See [store view reuse](VALIDATION-PROOFS.md#store-view-reuse).

[Relocating a closed library](PROOFS-CONTRACTS.md#link-separately-extracted-libraries) preserves
checked execution through typed catches and finally handlers. The proof requires every call target
to stay in the library and each method to appear at its relocated index with the corresponding
link table. A pending raise stores the original fault's method index, which moves with that method.
The pc, exception object and memory at the fault and after unwinding stay the same.

[Countdown](../Examples/Proofs/Countdown.lean) proves termination and zero return for all uint
inputs under its empty-memory precondition. [FillWords](../Examples/Proofs/FillWords.lean) proves a
fill for every admitted count, final sequence contents and confinement. Neither proof is a runtime
cost claim.

### Allocation and access

Memory tracks identity, layout, lifetime, initialized bytes, permissions and end sentinels.
Identities are never recycled. End pointers grant no byte access. Aliases share backing bytes;
readonly references restrict writes through that view, not writes through other authorized aliases.

`localloc` storage belongs to the current frame and expires at return. Return checks reject
escaping references and spans. The raw `localsinit` bit selects zeroed or unreadable initial bytes.
A zero-size request returns null. Nonempty reservations round to 16 bytes and charge
`Memory.stackLimit`: default zero, at most 65,536 bytes per activation. A positive quota requires
a deployment premise; it excludes ordinary frames, calls and probing overhead and does not prove
physical stack availability. Quota failure is a model fault; it is not automatically a CLR
exception.
The conventions assume the admitted .NET 11
[x64](https://github.com/dotnet/runtime/blob/v11.0.0/src/coreclr/jit/codegenxarch.cpp) and
[ARM64](https://github.com/dotnet/runtime/blob/v11.0.0/src/coreclr/jit/codegenarm64.cpp)
implementations. Heap-array lifetime and resource assumptions are in
[runtime storage](SOUNDNESS-RUNTIME.md).

### Virtual dispatch

`callvirt` of a virtual method of an admitted class extracts to `.callvirt method` with a `.virtual targets` link.
`targets` pairs each class with the body the CLR selects for its instances: the nearest
override on its chain up to the slot's class, or the slot's own body. A null receiver throws
`NullReferenceException`. A live receiver enters the body listed for its exact runtime class;
a receiver whose class the table omits is the model failure `outsideDispatchTable`.

For each slot owner, the extractor records which classes reach it through their base classes.
It reuses that result for subclasses and rejects a base chain that cycles before reaching the owner.

`ConstrainedCallsValid` re-resolves each table entry over the class catalog the extraction
emits: it walks the class chain through each class's admitted base, requires the slot to be
introduced by the called method (`NewSlot`), and requires the listed body's token, owner,
attributes and signature to match. It also requires every non-abstract catalog class that derives
from the slot's class to appear. Both the extractor and Lean reject a matching `newslot` anywhere
between the receiver and the slot owner, including on the receiver itself. If an abstract class
hides the slot with `new virtual` or `new abstract`, a subclass override implements that new slot.

The catalog is decoded metadata, trusted like the rest of
[extraction evidence](SOUNDNESS-EVIDENCE.md#independently-checked-extraction-evidence); an omitted
class can only make its instances fault, never run another class's body. The extractor rejects by
name a slot declared outside those assemblies, a derived class that is not admitted, an override
in another assembly, a concrete class that inherits an abstract slot, an explicit `MethodImpl`,
and generic virtual methods.

The closed world is a checked premise; it is not an assumption: a run that
reaches the call with an instance of an outside class ends in `outsideDispatchTable`, an
`unsupported` fault that is neither a return nor a named exception and that no refutation lemma
takes. Interface calls are not modelled.

## Aggregate storage

Aggregates are reference-free byte snapshots with initialization masks. Homes allocate their
validated size; stores reject size mismatches. Fields use validated offsets and types. Loads
do not invent initialized values. Sequential/explicit layouts are bounded by 65,536 bytes;
explicit overlap follows byte semantics. Layout proofs validate emitted bounds and consistency,
not CLR correspondence. See [layout assumptions](SOUNDNESS-RUNTIME.md#sequential-struct-layout).

## Method-body embedding

`MethodEmbeds` checks execution metadata, the declared signature, the layout environment, static
descriptors, call links and live instructions under a PC map. A body built as
`extracted.withCode code` keeps the signature and environment of `extracted` and clears its links and
static sites. Supply both tables at the replacement body's pcs. Entry, branch/call targets and resumable
fallthroughs must match. Expected holes (`.unadmitted`) constrain no actual code and cannot
occur on a successful expected path. Even a live inserted `nop` is outside this exact relation.
`cil_embed` computes a candidate map; the kernel checks every field.

`ProgramRefines` transfers successful runs with the same fuel and final memory. Outcome variants
transfer named throws with relocated PCs, preserving method and exception. They do not transfer
fuel exhaustion, unsupported-operation, invalid-state, memory or arithmetic faults.

[Region reuse](PROOFS-BINDING.md#move-a-run-that-starts-inside-a-region) requires program
agreement and closure under ordinary control flow and calls. `regionHandlersCheck` checks
a separate condition for suffixes. Each method with exception clauses must be absent or
included from pc zero. A pending `leave` in the input frame can resume outside a partial
suffix. Under these conditions, `runFaulting_congr_region` preserves the full fault state
used by the caller's recovery, including the memory after unwinding.

### Dead locals

| Relation | Preconditions | Guarantee and limit |
| --- | --- | --- |
| `MethodEmbedsDeadLocals` | Trailing null/unmodeled reference or bounded span slots; matching retained local/kind lengths; no parameter homes; opaque slots stay retained | Same memory, results and named throws. No invocation-certificate transfer or general `ProgramRefines` composition. |
| `AllocationRefinement` | Checked local renaming/initializers; ordinary frames without opaque vector locals or parameter homes; well-formed memory and bounded statics | Scalar results and caller-prefix preservation of allocations, bytes and authority (`BytesBelow`); caller collection states agree exactly and caller fields agree wherever the source holds null or a caller reference (`SlotsAgreeBelow`); named throws require valid arguments. Fresh identities/counters, caller fields holding fresh objects and arbitrary reference-valued postconditions need not match. |

Allocation refinement proves the complete dispatcher simulation with injective retained-allocation
and activation mappings. `ProgramRenaming` requires empty exception tables on both sides
of each method pair. Target methods beyond the source program can have exception handlers.
Extra private homes lie outside the mapped image. Contract transport also
requires scalar result encoding and postcondition stability under the caller-prefix relation;
confinement follows from execution. See [binding and transport](PROOFS-BINDING.md).

## Shared proof contracts and reduction

`OutcomeTrace`, `RunTrace`, `FrameSetup` and instruction contracts expose proved execution and
preservation facts.
Checked stepping, `rfl`, simplification and optional proved summaries produce kernel-checked terms.
Failed summaries install no declarations. A `VC` does not discover invariants or specifications.
[Loop scaffolding](PROOFS-BINDING.md#generate-loop-entry-and-cutpoint-scaffolding) supplies checked
setup equations; invariant preservation, termination and specification remain proof obligations.
