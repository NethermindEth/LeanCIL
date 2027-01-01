# Contract interface imports

Read this page to verify a caller against a contract that a separately compiled library
publishes in a sidecar file, `Lib.leancil.contracts`. It covers the `extract` options, the
sidecar schema, the form the caller theorem must have and what the result does and does not
establish, and how to call an interface member through a contract the caller
[assumes](#assumed-interface-contracts). Publishing a sidecar is in
[publishing verified contracts](CONSUMERS.md#publishing-verified-contracts); generic instances
and struct references are in [typed imports](TYPED-IMPORTS.md).

`extract` can bind a plain static external `call` to a contract slot. The implementation DLL is
read as metadata: its method bodies are not copied into the caller program, and the imported
method has no body in the unlinked program.

```
leancil extract App.dll 'App::Entry(ulong)' extracted scalar \
  --import Lib.leancil.contracts \
  --import-implementation Lib=/path/to/Lib.dll \
  --import-sha256 Lib=<independently-supplied-sha256> \
  --import-interface-sha256 Lib=<independently-supplied-interface-digest>
leancil check extracted
```

| Option | Meaning |
| --- | --- |
| `--import path` | A sidecar. Optional when `Lib.leancil.contracts` lies next to the application, where it is discovered. |
| `--import-implementation Lib=path` | The implementation DLL; an explicit path overrides discovery. The default is `Lib.dll` next to the sidecar, then next to the application. |
| `--import-sha256 Lib=hex` | The independently supplied SHA-256 of the implementation DLL. This option is required. |
| `--import-interface-sha256 Lib=digest` | The independently supplied interface digest. This option is required. |

A discovered sidecar is read only when a reachable call resolves to `Lib`, so sidecars of
uncalled libraries need no pins and never enter the extraction. A hash found in the same sidecar
cannot serve as the independent `--import-sha256` input. A supplied digest establishes byte
identity; it does not establish authenticity or prove the implementation.

`--import-interface-sha256` pins the canonical interface descriptor, including every Lean source
byte, and is required before the interface is staged or compiled. Obtain it through your
accepted publisher channel. Interface sources can execute Lean metaprograms and IO with verifier
permissions, and accepting their digest accepts execution of those exact sources. A digest is
neither a sandbox nor independent publisher authentication. Rechecks enforce the recorded
independent interface pin before compilation.

`check` reopens recorded sidecars and implementations and recomputes their hashes, metadata,
generated CIL, import slots and interface sources. After the DLL changes it reports both the
expected and actual implementation SHA-256. CLI path/hash overrides can be supplied again for
an explicit recheck. `identity.json` records sidecar and implementation paths relative to the
output directory, as it does `assemblyPath`, so a moved extraction rechecks against the moved
files.

## Resolving imports from SDK assets

`resolve-imports` turns SDK output into the explicit `--import` and `--import-implementation`
arguments of `extract`. It only locates files: `extract` never reads deps.json or NuGet assets,
and the independent pins stay required.

```
leancil resolve-imports bin/App.dll --library Lib \
  --assets obj/project.assets.json --runtime-identifier linux-x64 \
  --rid-graph "$(dotnet msbuild App.csproj -getProperty:RuntimeIdentifierGraphPath)" \
  --output resolved.json
```

| Option | Meaning |
| --- | --- |
| `--library Lib` | A library to resolve; at least one, repeatable. List every required library, including transitive contract dependencies: sidecar dependencies are not followed. |
| `--deps file` | The deps file. The default is `App.deps.json` next to the application. |
| `--assets file` | The NuGet assets file, `obj/project.assets.json`. One of the deps and assets files is required. |
| `--package-root directory` | An extra package root, repeatable; the `packageFolders` of the assets file are used too. |
| `--runtime-identifier RID` | The target RID; it must not conflict with the deps file's runtime target. |
| `--rid-graph file` | The SDK's `PortableRuntimeIdentifierGraph.json`. |
| `--profile name` or `@profile.json` | The execution profile; see the architecture rule below. |
| `--output file` | Write the result as JSON there. The default is standard output. |

Only `net11.0` targets are accepted. The command does not restore, use the network, or infer a
RID from the host.

Selection follows the .NET 8+ host and NuGet. RID fallback is NuGet's breadth-first
`RuntimeGraph.ExpandRuntime` over the SDK's `PortableRuntimeIdentifierGraph.json`. For
`linux-x64` the fallback list is `linux-x64`, `linux`, `unix-x64`, `unix`, `any`, `base`; the
host's built-in list is the prefix of that list through `any`. A deps.json `runtimes` section
is never read; the host ignores it too unless `UseRidGraph` is set. A library's best-matching RID
group replaces its whole portable `runtime` group; with no match, the portable group applies. A
library with RID-specific runtime assets needs `--runtime-identifier` and `--rid-graph`.

deps.json assets are probed in the application directory as hostpolicy does: at `localPath`
(written for executables), else at a RID asset's relative path, else at the bare file name.
Package assets are probed at `<root>/<package path>/<asset path>`. Copies with different bytes
are rejected.

The RID must be x64 or arm64. A fallback that ends in another architecture is rejected.
`--profile` defaults to scalar, as `extract` does; any other profile must agree with the RID's
architecture. Compile assets never become implementations. A reference-only selection fails.

`Nethermind.LeanCIL.LeanCilContractsAttribute(string digest)` on the runtime or reference
assembly advertises the interface digest; declare it in the library source with assembly-only,
non-repeatable usage. The attribute locates a sidecar and pins nothing. The resolver looks for
`Lib.leancil.contracts` and `contracts/<digest>.leancil.contracts` in the application,
implementation and package directories. The located sidecar must name the library and, when
advertised, carry that digest. The output lists each import's library, asset path, matched RID,
implementation and sidecar, plus the arguments for `extract`.

## Sidecar schema 1

Required fields of a sidecar:

- `schema`, `semanticsVersion`, `formatVersion`: each is `1`.
- `frameworkKey`: SHA-256 of the sorted framework source manifest described below.
- `assemblyIdentity`, `mvid`, `targetFramework`, `implementationSha256`, and
  `isReferenceAssembly`: exact implementation metadata and bytes. Target framework
  is `.NETCoreApp,Version=v11.0`. Reference assemblies are authoring-only; caller proofs can be
  checked, but no successful verification report is published.
- `interfaceModules`: module names and full Lean source strings. Names are plain
  dotted identifiers. Framework, toolchain, generated, example and test module
  roots and the driver's `LeanCIL*` modules are reserved. Names are compared
  ignoring case, since case variants collide on Windows and macOS. Duplicate
  modules and conflicting definitions are rejected.
- `interfaceDigest`: the canonical descriptor digest described below.
- `exports`: exact assembly-scoped method identity, Cecil full signature,
  `parameterCount`, `hasThis`, `returnsValue`, `visibility`, `contractConstant`,
  `closureDigest`, `profiles`, and `kind` (`method` or `outcome`).
- `certifications`: records with `identity`, `profile`, `implementationSha256`,
  `interfaceDigest`, `closureDigest`, `theorem`, `statement`, `statementDigest`,
  and `staticIdentities`. Each static entry has a decimal-string `identity`,
  `assemblyIdentity`, and `fieldName`. The selected record must bind the
  selected export, profile, DLL and interface. An [assumed](#assumed-contracts) record gives
  `assumption` in place of `theorem`, `statement` and `statementDigest`.
- `dependencies`: an empty array in version 1.
- `fullVerificationLocator`: optional provenance metadata. This importer does not
  fetch or verify the named artifact.

Unknown properties, duplicate JSON properties, missing fields and invalid digest or identifier
forms are rejected. Methods must be static, non-virtual, public or protected, non-P/Invoke and
non-generic. Instance, constructor, function pointer and virtual call sites are rejected.
Import signatures must use supported parameter and result types with matching assembly-scoped
type identities. A parameter may be a primitive integer, a byref to one or to a struct the
library defines (see [typed imports](TYPED-IMPORTS.md)), or a `Span<T>` or `ReadOnlySpan<T>` of a
primitive integer `T`, which crosses the boundary as one `.bufferSpan` value; a result is `void`
or a primitive integer. Profiles must name an exact built-in profile; custom profiles are not admitted.

For an implementation DLL, the selected export is validated with its independently pinned
direct dependencies and its explicitly declared initialization assumptions, unless its
certification is [assumed](#assumed-contracts). Its own reachable
static identity set must match the selected certification exactly. This validation checks
metadata and serialization; it does not verify the imported theorem.

An optional `initializationAssumptions` descriptor records each exported profile's sorted
assembly/type pairs and participates in the interface digest. Each local type must have a
static constructor in the selected implementation. These premises require the implementation
DLL; a reference-only import is rejected. Imported dependency premises must match those reached
by implementation validation exactly. The exporter kernel-checks and structurally audits
equality with the generated `Extracted.initializationAssumptions` list. Callers propagate this
list into their generated source, identity and report; exporting such a caller propagates it
again. The assumptions are deployment premises that initialization completed successfully. They
are not CLR initialization theorems or field-value guarantees. Recorded `staticValues`,
including unknown ones, are unexportable, and forced full verification rejects initialization
premises.

Each node's static identities are checked with those of its direct imports before output, and a
collision reports both scoped field names. Extraction does not compare every pair of graph
nodes: conditional transitive proofs retain the `StaticWorldValid` premises, and
[full verification](FULL_VERIFICATION.md) checks all descriptors of its linked program with
`linkChecked`, including those of dependencies linked into an imported library.

The framework manifest lists `CIL.lean`, all `CIL/**/*.lean`, and `lean-toolchain`
in ordinal relative-path order. Paths use `/`. Each line is `path=sha256(bytes)`.
Join lines with `\n` and no final newline, then hash the UTF-8 bytes. The CLI
uses the framework sources packaged with the executable. It does not read them from the current
working directory. The framework key identifies the framework sources. It is not a semantic
preservation theorem.

The canonical interface descriptor serializes these fields in this order:
`schema`, `semanticsVersion`, `formatVersion`, `frameworkKey`, `assemblyIdentity`,
`targetFramework`, `interfaceModules`, `exports`, `dependencies`. Use compact
`System.Text.Json` serialization with the declared record field order, camel-case
property names, and its default string escaping. Arrays retain their order.
Every interface module source and every qualified contract name is included in this digest.
The descriptor excludes MVID, implementation SHA-256, certification records and
full-verification locator, so a rebuild can retain its interface digest when its
source interface and assembly identity do not change.

`closureDigest` is recomputed from the canonical exported contract closure and
must equal the selected certification record. The closure includes definition values,
theorem/inductive types, constructor metadata and recursor computation rules.

A certification record does not supply a Lean implementation proof. Its theorem,
statement and statement digest are publisher provenance accepted by
the consumer, and are reported as such. No pinned digest covers them: the
interface digest excludes certifications. `statementDigest` hashes the UTF-8 `statement` that
the theorem audit returned, and hashing the reported statement cannot
authenticate a publisher's theorem. Reports therefore set `certificationAuthenticated` to `false`
and record the `sidecarSha256` the text came from.

## Generated proof interface and guarantees

Import slot `j` is `Extracted.program.length + j`. `Extracted.lean` contains its
full method identity, shape and closure digest. The kernel-checked
`ManagedCallsValid` certificate binds each live raw external call to that slot.
It checks call opcode, identity, type arguments, argument count, receiver and
return arity. The implementation hash is absent from `Extracted.lean`.

`ExtractedImports.lean` imports the declared interface sources and defines:

```
def Extracted.ImportsHold (linked : _root_.CIL.Program) : Prop :=
  @_root_.CIL.Safety.MethodContract.Holds _ _ _root_.Library.Contract linked <absolute-slot>
```

Several slots form a conjunction. The selected kind uses the fully qualified
framework `MethodContract.Holds` or `OutcomeContract.Holds` predicate. Both the
framework predicate and selected contract use `_root_` qualification, so an
`Extracted` namespace declaration cannot replace either one. Lean checks
that the named value has that framework contract type. The audit compares
the head constant of that type, so a contract typed through an `abbrev` of
`MethodContract` or `OutcomeContract` is rejected; declare it with the framework
structure directly. A user-defined
`Contract.Holds` predicate cannot replace this check. Each contract applies to
the linked program and its absolute slot. No body, axiom, summary or
implementation proof is generated for an import.

The caller theorem must have the conditional form:

```
CIL.Safety.HoldsGiven Extracted.program Extracted.ImportsHold claim
```

This form retains both `Links` and the required imported contracts. The theorem audit
(`leancil-audit`, on replayed oleans) compares the compiled theorem type with this
application structurally, so no binder may precede it, and requires the compiled
value of `Extracted.ImportsHold` to equal the conjunction rebuilt from
`identity.json`: each slot's root contract at the canonical `Nat` numeral. An
interface `OfNat` instance, notation or elaborator therefore cannot retarget a
slot. This shape check does not establish that an arbitrary `claim` is useful.
The caller proof supplies the intended claim. A concrete linked implementation
must separately discharge the import contracts before this conditional result
can establish an unconditional application guarantee.

The verifier stages the exact interface sources, includes them in proof cache
identities, compiles them, and performs kernel replay. `leancil-audit` then
validates the interface declarations and computes each canonical closure from the
replayed oleans, without running interface code; no compiler output is read, so
an interface macro or elaborator cannot forge a closure. The compiled interface
artifacts are hashed before replay and must keep those hashes after the audit
and before each later step. Consumer workspaces also
reject source-name collisions and include their hashes in snapshot checks.
A `verified.json` certificate lists `imports` accepted via `published-certification`, or
`assumed-contract` for an [assumed contract](#assumed-contracts), as well as `contractImports`; CLI output states the conditional assumptions and deployment
obligations.
Hashes and certification records never discharge those assumptions.

`identity.json` schema 4 records each slot's identity, implementation path/hash,
kind, sidecar path/hash, interface digest, contract constant and closure digest.
It also hashes each generated interface source, and records each
[assumed interface contract](#assumed-interface-contracts) with its slot and the options that
named it. The final extraction recheck
runs before a successful report is published. A manifest of another schema is
rejected; run `leancil extract` again.

## Scheduling resumable executions

Use `CIL.Safety.Resumable.Schedule.start` to explore interleavings of several
[resumable invocations](#resuming-an-imported-call). Supply a shared world, one execution
per worker, a handler per worker and an optional wake rule per worker. Each worker has
a stable `Fin count` index and keeps its own CIL memory, stack and remaining fuel. Check
that externally supplied indices are in range before constructing them. Put shared
resources in the world. A worker runs ordinary instructions without interleaving until
it reaches a direct static import, a selected interface effect or a terminal outcome.

Choose an index from `state.enabled` and call `state.step? index`. For a new request the
handler receives the call and the current world. Returning `(nextWorld, none)` records a
wait and commits the world update once. A waiting worker becomes runnable when its wake
rule offers `some (nextWorld, response)`. Inspecting the enabled set leaves the world
unchanged. Selecting that worker commits the wake response and resumes its saved call.
The default wake rule leaves every wait pending. Selecting a blocked or finished worker
returns `none`.

Explore separate branches with `state.replay? choices` on the same immutable snapshot.
For two workers that each read, increment locally and write a shared counter initially
at zero, `[0, 0, 1, 1]` yields two. With `[0, 1, 0, 1]`, both workers read zero and
write one. Replay rejects an illegal choice. An empty list preserves the current state,
even if work remains. Pass `result.choices` to the original starting snapshot to repeat
the whole run with the same model and inputs.

Inspect `state.statusAt index` for each worker. The overall `state.status` is `.runnable`
while any worker can step. Otherwise it reports `.fuelExhausted` for exhausted invocation
fuel, then `.faulted` for other failures, then `.blocked` for unresolved waits, in that
priority order. Only successful returns from every worker give `.completed`. Progress
depends on the chosen schedule and wake rules. The model assumes no fairness or CLR
thread scheduling behavior.

## Selecting external effects

Use `--external-effects effects.json` to handle a call outside the extracted program
with a Lean [resumable handler](#resuming-an-imported-call). Supply the full assembly
identity from the caller's reference and the complete method signature, including the
return type. For example, a client that calls `Client.Storage.Read` can use this manifest.

```json
{
  "schema": 1,
  "opaqueTypes": [],
  "calls": [
    {
      "assembly": "Client.Data, Version=1.2.0.0, Culture=neutral, PublicKeyToken=null",
      "signature": "System.UInt64 Client.Storage::Read(System.UInt64)",
      "kind": "static"
    }
  ]
}
```

```
leancil extract App.dll 'App::Entry(ulong)' extracted --external-effects effects.json
leancil check extracted
```

List one or more distinct calls. `kind` defaults to `static` and `opaqueTypes` must be
empty. For a static effect the caller must use an unprefixed `call` to a nongeneric method
on a nongeneric type. Parameters and results can be integer primitives, including `bool`,
`char` and native integers. A method may also return `void`. The two
[Monitor calls](#checking-a-c-lock) accept an object and, for Enter, a Boolean byref.
Two [integer field operations](#reading-and-exchanging-an-integer-field) accept a
reference to a specific mutable `Int32` field. Builtin models and bodies pinned by
`--reference` take precedence. An unused selection adds no import slot.

Each reached target has one slot in `Extracted.imports`. Every use of that imported identity
in the same method needs a direct link, even when two instructions use different metadata
tokens. Unreachable instructions have no links, so extraction rejects a method containing
both live and dead calls to the same import. A dead call to a different member adds no slot.

An effect alone needs no sidecar and adds no `Extracted.ImportsHold` premise. Its handler
models the dependency, so a proof about its responses applies to that model. Contract
export and full implementation verification require a contract for each reached effect.
The integer field operations require a handler alone. Extraction rejects an explicit
contract import or digest pin for their assembly.

Other effects can share a slot with an imported contract for the same method. A contract
for another method or overload in the same assembly leaves the effect independent.
An adjacent sidecar on its own does not select a contract for an effect. An explicit
import or either digest pin triggers the ordinary checks for both pins and all caller
proof obligations.

Keep the manifest with the extraction. The `externalEffects` entry in `identity.json`
records its relative path, SHA-256 digest and the resolved assembly, signature, identity,
slot and optional contract constant of each reached call. Both `check` and `verify` read
the recorded path and reject changed manifest bytes or mismatched bindings. When the
assembly or extractor changes, `verify` recomputes the reached calls using the same
pinned manifest. For a reached effect, `verified.json` includes the digest and bindings
without the manifest path. Run `extract` again to change the selection.

### Checking a C# lock

Use the [Monitor manifest](../Examples/Monitor/external-effects.json) for the two static
calls that the .NET 11 compiler emits for `lock (gate)` on a `System.Object`. Match
`System.Threading.Monitor.Enter(System.Object,System.Boolean&)` and
`System.Threading.Monitor.Exit(System.Object)` in the specified `System.Threading`
assembly. Keep `opaqueTypes` empty. A method that reaches a selected Monitor call can
carry the object argument and the compiler's object temporary. Pass the object directly to
Monitor. A managed wrapper taking `System.Object` as a parameter cannot forward it on
behalf of another method. An unused entry gives other methods no additional permissions.

The checked executor accepts a null object or the origin of a live object allocation.
Unlike an interface dispatch, this static call passes null to the handler. Enter also
requires a mutable byref with read and write access to one byte. The
[ownership model](../Examples/Monitor/MonitorModel.lean) reads an initialized false flag
and writes true when it acquires the lock. It tracks the owner and recursive depth by
allocation identity. Only the owner can release a level. The model treats an invalid
release as a failure without specifying a CLR exception type.

In the [division example](../Examples/Monitor/LockSafety.lean), a competitor owns the
object when the caller first attempts Enter. The handler leaves the call pending.
After the competitor releases the lock, the caller retries with its saved frame and
flag. The original `finally` releases one level on a normal return or division by zero.
A null argument raises before acquisition, so the flag stays false and the caller skips
Exit. [Removing Exit](../Examples/Monitor/MissingRelease.lean) preserves the quotient
and violates the same lock balance condition.

The consumer chooses the thread identities, serializes lock operations and supplies the
competitor's release. These examples establish properties of those finite executions.
They assume no fairness and give no guarantee of eventual acquisition, CLR memory ordering
or agreement with a particular runtime implementation. Run the compiled examples with
`dotnet run --file scripts/Test.cs -- --suite monitor`.

### Reading and exchanging an integer field

Use [the field manifest](../Examples/Monitor/atomic-effects.json) with
`--external-effects` to select the static `System.Threading` 11.0.0.0 overloads
`Volatile.Read(ref int)` and `Interlocked.CompareExchange(ref int, int, int)`.
Both return an `int`. The [compiled example](../Examples/Monitor/AtomicCell.cs) passes
`ref value` as the first argument. The field must be a plain, mutable instance `Int32`
declared by the caller's own nongeneric class. A byref parameter, a static or readonly
field, or a field on another declaring type fails extraction.

The `ldflda` and its selected direct call must stay together. The caller can compute
the replacement and expected values above the field using argument and local loads,
integer constants, `Int32` field loads, addition and subtraction. Extraction rejects a
branch into the argument expressions or call, pointer arithmetic on the address and
attempts to carry the address through a return or `leave`.
See [field operand checks](SOUNDNESS-EVIDENCE.md#selected-integer-field-operands).

Use `Resumable.invoke` with the extracted program and imports. A null receiver throws
at `ldflda` before the handler runs. The first element of `call.arguments` is the live
object. Inspect `call.field` for its declaring type, field index, name and declared type.
`call.readField` reads the initialized four-byte word. Only an exchange permits
`call.writeField replacement`, which returns the updated memory. An exchange requires
both read and write access even when the words differ.

The [example handler](../Examples/Monitor/AtomicModel.lean) compares the previous word
with the expected value. On a match it returns the updated memory, and on a mismatch
it keeps the original memory. Both paths return the previous word.
The [read](../Examples/Monitor/AtomicRead.lean) and
[exchange](../Examples/Monitor/AtomicExchange.lean) proofs distinguish two receivers
and check that neighbouring fields keep their values. The caller supplies the handler,
its serialization policy and the memory for each [retry](#resuming-an-imported-call).
The proofs give no CLR memory ordering guarantee. A reachable CIL `volatile.` prefix
remains unsupported.

### Selecting interface effects

For an unprefixed `callvirt` to a nongeneric interface member, put `"kind": "interface"`
on a manifest entry with the same full identity and signature requirements. For example,
the following entry selects an instance method that takes two integers.

```json
{
  "kind": "interface",
  "assembly": "Spec, Version=1.0.0.0, Culture=neutral, PublicKeyToken=null",
  "signature": "System.Int32 Spec.ILimits::Scale(System.Int32,System.Int64)"
}
```

Alternatively, pass `--assume-interface-effect 'Spec.ILimits::Scale(int,long)'` to
`extract`. Repeat the option for additional members. The
[interface selector rules](#assumed-interface-contracts) apply, including qualification
by assembly when needed. Selecting the same member twice is an error. Both forms produce
the same checked slot. The extraction records command-line selectors for replay and only
records a manifest path and digest when a file was supplied.

An effect can stand alone or share its slot with an assumed interface contract. A selected
contract keeps its empty-footprint check, proof premise and deployment obligation. A
contract alone cannot suspend the call. A selected interface effect only admits an opaque
receiver parameter when the caller reaches the member. It does not grant access to
receiver fields or supply an implementation.

## Resuming an imported call

For a checked extraction, use `CIL.Safety.Resumable.invoke` with `Extracted.program` and
its own `Extracted.imports`, followed by fuel, entry index, arguments and memory. The result
is either `.done` with the ordinary return or fault state, or `.request` with a checked call
and its continuation. Slot zero starts at `program.length`. Direct static calls to external
import slots without `tail.` or `constrained.` can suspend. A selected interface call checks
its receiver first. Null throws `NullReferenceException` without a request. Otherwise the
handler receives the object reference followed by the arguments in declaration order.
Primitive arguments and results must have the declared stack width. Narrow results use
the same conversion as a managed `ret`. Managed bodies and builtin models run normally.

For deterministic tests, `CIL.Safety.Resumable.advance? execution answer` handles **one**
request. Inspect the slot, site and arguments in `answer`. Return `none` for an unexpected
interaction or `some response` to run up to the next request or final outcome. Advancing
a finished execution or declining the request yields `none`, not a successful test.

For example, test `Acquire(7); try { return Read(7); } finally { Release(7); }` by
answering `Acquire` once and keeping the execution stopped at `Read`. Use that same value
twice: return `42` in one branch and raise an exception in the other. In each branch expect
`Release(7)` next, answer it, then check for the original result or fault at `Read`.
Matching the final outcome matters: an extra request should fail the test too.

For automatic handling, `CIL.Safety.Resumable.resume handler world execution` runs until
completion or blocking.
The handler receives the request and world. Return `(nextWorld, none)` to keep the call
pending with its original memory, or supply `some (.returned memory values)` or
`some (.raised memory fault)` to continue. Pass the saved computation back to `resume`
to retry just that request. A retry does not restart the caller or replenish its fuel.

If memory changes while the call is pending, pass `Resumable.retryAt memory execution`
to `resume`. The executor rechecks the retained arguments in that snapshot before
invoking the handler. A selected field keeps its original receiver and field identity.
The executor checks its lifetime, readable initialized bytes and any required write
permission again. Invalid arguments or a wrong-width return fault at the original call
with the retry memory. A completed execution stays complete.

A raised response carries no exception object. The faults `.arithmetic .overflow` and
`.arithmetic .divideByZero` act as they do when a managed callee raises them. They run `finally`
handlers, and a typed `catch` of a matching class receives a
[fresh object](SOUNDNESS-RUNTIME.md#fault-exceptions). A `.thrown` or `.thrownClass` response can
run a `finally` handler, but reaching a typed `catch` produces `unsupported` even when the
exception class matches exactly. A null dereference response is `unsupported` in every protected
range, because it does not say which access raised the exception.

### Postconditions and world invariants

Use `CIL.Safety.Resumable.Ensures program imports method handler arguments initial world post`
to prove that some finite fuel suffices for this input. The handler must reach a normal
return satisfying `post finalMemory finalWorld values`. A pending call, uncaught exception,
unsupported operation or exhausted fuel fails `CIL.Safety.Resumable.Returns`, even for a
postcondition that accepts every result.

By default the first block stops the run. Supply `(retries := 1)` to allow one retry from
the updated world. For a saved computation, use
`CIL.Safety.Resumable.resumeMany handler attempts world execution`. Zero attempts leave
the computation untouched. Each attempt runs until completion or the next block.

Prove `CIL.Safety.Resumable.Handler.Preserves handler invariant` for every request and
every initial world satisfying the invariant. This includes the world left by a handler
that raises or blocks. Given that proof and the initial invariant,
`CIL.Safety.Resumable.invoke_preserves` covers the first attempt and
`CIL.Safety.Resumable.resumeMany_preserves` covers any finite sequence of retries.
With an empty import table, `CIL.Safety.Resumable.invoke_empty` rules out requests.
`CIL.Safety.Resumable.resume_invoke_empty` preserves the world and the full ordinary
outcome at equal fuel, including the complete fault state.

The consumer supplies the handler, its memory behavior and the initial world. Use the
program and slots from the same validated translation. A proof about this model leaves
CLR behavior and scheduling fairness unproved. An invariant alone gives no termination
guarantee. For separately selected import contracts, retain
`CIL.Safety.HoldsGiven Extracted.program Extracted.ImportsHold claim`. The linked
implementation still has to satisfy each contract.

## Assumed contracts

A method whose body leaves managed code, such as a zkVM accelerator that calls a `[DllImport]` or
`[LibraryImport]` function, has no IL that an implementation proof could cover, and a managed
method's proof may not exist yet. Its publisher can
[export its contract as an assumption](CONSUMERS.md#assumed-contracts-of-native-backed-or-managed-methods):
the export and its certification records both carry `assumption`, the publisher's statement of why
the contract is trusted, and the certification has no `theorem`, `statement` or `statementDigest`.
The interface digest covers the export's `assumption`, so the caller's pinned digest fixes whether
each export is assumed: a certification whose `assumption` differs from its export's is rejected.

An assumed certification records no static identities, and its export has no initialization
assumptions. On import it passes every metadata, signature, visibility, profile, implementation
SHA-256, interface digest and closure check that a proved one passes. It requires the
implementation DLL. Either the selected method, or a method of its own module that its body calls
transitively, is a P/Invoke; or the method is managed, and its body passes extraction admission
under the profile with no imports or initialization assumptions, so only the proof is skipped.
Taking a method's address is not a call. The P/Invoke check establishes only that the body
reaches native code, not that its behaviour comes from it: none of that body's IL is validated, so
its contract rests on the publisher's assumption alone.

A proved export whose extraction imports an assumed contract, directly or through its own imports,
lists each one in `assumedDependencies` (`assemblyIdentity`, `identity`, `assumption`), also under
the interface digest. Importing that export validates its implementation against its own imports
and rejects it when they rely on an assumed contract the list does not name.

The caller theorem keeps the conditional `HoldsGiven ... ImportsHold` form, so the assumed contract
is a hypothesis of the caller's result exactly as a published one is. `verified.json` lists every
assumed contract the caller relies on, anywhere in its import graph, in top-level
`assumedContracts`. Each import that reaches one has `acceptedVia` set to `assumed-contract`, its
`assumedContracts`, and a deployment obligation stating that no proof covers it; a directly assumed
import also carries its `assumption` and no certification theorem or statement. Each
`contractDependencies` node whose exports are assumed has `acceptedVia` set to `assumed-contract`, its
`assumedContracts` and `deploymentObligation`. The CLI prints `Verified assuming unproved
contracts` and each assumption, and a gate row has status `verified-assuming`. Forced full
verification rejects an import that is assumed or relies on an assumed contract.

## Assumed interface contracts

A caller that receives an interface from an assembly outside the extraction can call its members
through contracts it states itself. No implementation is named or pinned: each contract is assumed
of every implementation the runtime can select, so the caller's result is conditional on it and no
check ever discharges it.
Each member is one linked method in the model, so the assumption also covers determinism: each
call's result and effect are determined by the receiver, the arguments and the modelled memory,
and two calls on the same receiver with unchanged memory return the same value. An
implementation whose result depends on state outside the model, such as a mutable static or
another thread's writes, does not meet it.

```
leancil extract App.dll 'App.Rules::SizeLimit(Spec.ILimits)' extracted scalar \
  --assume-interface-contract 'Spec.ILimits::get_IsEnabled()=Contracts.enabled' \
  --assume-interface-contract 'Spec.ILimits::get_MaxSize()=Contracts.maxSize' \
  --assume-interface-source Contracts=Contracts.lean
```

| Option | Meaning |
| --- | --- |
| `--assume-interface-contract 'Type::Member(parameters)=Module.constant'` | The `MethodContract` assumed of every implementation of an instance member, named as in a method selector. The contract's first argument is the receiver. |
| `--assume-interface-source Module=path.lean` | The Lean source that declares the contracts. Required when a contract is given, and rejected without one. |

The extractor resolves each selector against the assembly references of the input and its
pinned assemblies. An unqualified declaring type must name exactly one assembly. To select
among assemblies with the same type name, prefix the selector with its assembly scope, as in
`[Spec,1.0.0.0]Spec.ILimits::get_MaxSize()=Contracts.maxSize`. For a signed or non-neutral
assembly, use `[name,version,culture,publicKeyToken]`, with `neutral` for an empty culture
and `null` for an absent token. Both the receiver and the member must belong to that assembly.

The admitted shape is narrow:

- The declaring type's assembly is neither selected, pinned with `--reference`, nor a platform
  assembly. The extractor does not read that assembly: the platform table states the type as a
  nongeneric interface, and Lean admits a parameter of it only at that kind. The statement is
  part of the assumption; the strict audit checks it when the assembly's image is supplied. The
  contract covers every body the runtime can select for the member, whatever its declaring type.
- The member is a nongeneric instance member of a nongeneric type, with the default calling
  convention, called by an unprefixed `callvirt`. A `constrained.` call keeps the
  constrained-call resolution it has without the options.
- Values of the type are admitted only as parameters. A local, field, return value or array
  element of the type remains unsupported.
- Each reachable member needs a contract, a [selected effect](#selecting-interface-effects)
  or both. An unreachable `callvirt` can name a different member on the same opaque
  interface. Lean checks the owner and member signature against the metadata. The call
  has no link and cannot execute. The extractor accepts integer parameters and an integer
  or `void` result for this case.
- A contract must be a `MethodContract` whose footprint is empty for every input, for members
  that change no memory the caller can see. `ExtractedImports.lean` checks this by `rfl`, so
  verification fails for a contract whose footprint is not definitionally `[]`.

An interface assumption applies only to its exact type and assembly. Once the platform
table describes an interface, Lean requires a definition for every unlinked call owner in
that assembly. The extractor rejects an unreachable call to another undescribed type,
including a generic method on that type.

Each reached member gets a slot after the published imports. The `callvirt` checks its
receiver: a null receiver throws `NullReferenceException` before any implementation runs.
Otherwise it calls the slot, whose behavior is exactly what `Extracted.ImportsHold` assumes. The
caller theorem has the conditional form of the previous section, and the audit rebuilds the
premise from `identity.json` in the same way.

`check` replays the recorded options; passing them again is rejected. Verification reports each
contract on the CLI as an assumed interface contract and lists it in `verified.json` under
`interfaceContracts`, accepted via `assumed-interface-contract`, beside its premise in
`contractImports`. Each assumption also appears in `assumedContracts` alongside any assumptions
from published imports. Gates report `verified-assuming` for a caller that relies on one.
An extraction with an assumed interface contract cannot export contracts and
cannot use full implementation verification, since nothing discharges the assumption.

## Assumed contracts of the extracted assembly's methods

To prove a private helper separately, pass `--assume-contracts assumed.json` to `extract` for
both the caller and the helper. The helper can belong to the selected assembly or to a pinned
`--reference`. The file names each method and the Lean modules that declare its contract.

```json
{
  "schema": 1,
  "modules": [{ "name": "Fixture.Contracts", "path": "Contracts.lean" }],
  "contracts": [{
    "method": "Fixture.Ops::AddOne(ulong)",
    "contract": "Fixture.addOne",
    "kind": "method",
    "assumption": "AddOne is proved by its own gate."
  }]
}
```

Each `method` selector must resolve in exactly one pinned assembly. If the file lists methods
from several assemblies, every extraction using it must pin all of them. List the other
assemblies in the callee's `references` even if its body never calls them. Constructors, interface
members and generic methods or declaring types are excluded. The `kind` is `method` by default
or `outcome`. The `assumption` explains why the contract is assumed.

An unprefixed `call` or `callvirt` links to an import slot. The kernel checks the definition
token, assembly scope, arity, receiver and result shape. The caller's extraction skips checking
the assumed body and its static initialization. A virtual call assumes the contract for every
reachable override and assumes the receiver, arguments and modelled memory determine the
result and effect. Extracting the method itself as the entry still selects its body.

Module paths are relative to the manifest. Keep the modules outside the proof root. They are
staged as [contract interface](#generated-proof-interface-and-guarantees) sources for every
extraction that names the file, so the callee's proof can import the same definition. They may
depend on each other and trusted `CIL` and toolchain modules.

The binding appears in `verified.json` with `acceptedVia` set to `assumed-contract` and in
`assumedContracts`. The extraction's `identity.json` records the file's path and SHA-256,
module names, the entry's contract constant if listed, and whether the program is handler-free
in `assumedContractsFile`. Each local slot has a `local` descriptor and an empty `closureDigest`
at extraction time. After kernel replay, `verified.json` records the audited canonical closure
digests by constant in `localContractDigests`. The `check` command replays the
manifest and rejects changed inputs. Contract export and forced full verification reject
extractions with local slots.

Set `assumptions` in each gate or in `defaults` to the file path relative to the gate manifest.
Set a gate's `assumptions` to `""` to clear the default and extract the real helper bodies.
A `verified-assuming` row becomes `verified-composed` only if all its slots are local and each
is covered by a `verified` production row. Each covering proof must meet all of these conditions.

- Its entry matches the assembly SHA-256 and MethodDef token of the assumed method.
- The entire recorded feature profile matches, including the capability flags.
- The caller pins every assembly the proof uses, including references, with the same SHA-256.
- The contracts file and the module names and source hashes match.
- The audited contract definitions and their dependencies have the same canonical closure
  digest. Identical source can elaborate to different terms in different builds. The
  `libraryKey` must also match because the closure refers to trusted library and toolchain
  declarations by name.
- The proof has no initialization or static-value assumptions. The callee has no imports.
  A typed catch or finally clause is part of the callee's checked execution and can be
  relocated with it.
- It states `C.Holds Extracted.program 0` for the generated program, canonical zero and the
  same contract constant declared by one of the file's modules. A `HoldsGiven` premise or a
  contract declared in the proof module cannot discharge a caller.

A `callvirt` that can reach an override leaves the row conditional. The slot records
`dispatched` in this case. Composed rows still contain slots and cannot discharge further
callers. Cycles remain visible as `verified-assuming`. The `--require-results` check recomputes
composition across all plan groups using their trusted result files. Missing or duplicate
callee rows cannot discharge a caller, even if an earlier result reported composition.

The kernel checks each proof independently. The gate matches the premises of
`CIL.Safety.composed` without building a single kernel term for the linked program.
The individual caller's `verified.json` still records its assumptions.

## Transitive imports

[Transitive contract imports](CONSUMERS.md#transitive-contract-imports) states how to supply and
pin a dependency graph. The graph rejects cycles before method validation. Each library
implementation is checked against its declared direct dependencies with separate call slots,
and validation compares its actual static identity set with its certification record. A
supplied library does not authorize an undeclared dependency.
