# Command-line reference

This page documents every `leancil` command: its arguments, options, output files and failure
modes. For one complete verification, read the [getting-started guide](GETTING-STARTED.md) first.

| Command | Purpose | Reference |
| --- | --- | --- |
| `leancil list assembly.dll` | Print the method signatures of an assembly | [Discover and select methods](#discover-and-select-methods) |
| `leancil extract` | Validate a method and its reachable calls and translate them to Lean | [Extract](#extract) |
| `leancil blockers` | Report everything that stops `extract` for a list of methods | [Report extraction blockers](#report-extraction-blockers) |
| `leancil check` | Compare extraction artifacts with their assembly and settings | [Check](#check) |
| `leancil verify --deep-checks` | Reconfirm in the kernel that an extraction's method bodies and carried metadata rows are those of assembly files with stated digests | [Deep verification](#deep-verification) |
| `leancil new-proof` | Write a starting proof with marked holes | [Start a proof](#start-a-proof) |
| `leancil verify` | Check, kernel-replay and audit one theorem | [Verify](#verify) |
| `leancil verify-batch` | Verify many requests in one session | [Batch verification](CONSUMERS.md#batch-verification) |
| `leancil gates` | Build, extract and verify a catalog of methods, profiles, proofs and regression variants, or plan it over jobs | [Run a proof catalog](CONSUMERS.md#run-a-proof-catalog) |
| `leancil bindings` | Write or check the proof sources a binding catalog generates | [Binding catalogs](CONSUMERS.md#binding-catalogs) |
| `leancil workspace` | Generate a method's extraction into a Lake package for editor goals | [Editor workspace](#editor-workspace) |
| `leancil watch` | Rebuild, re-extract and verify on change | [Watch](CONSUMERS.md#watch) |
| `leancil export-contracts` | Publish verified contracts as a sidecar | [Export contracts](#export-contracts) |
| `leancil resolve-imports` | Locate contract sidecars and implementations from SDK output | [Resolving imports](CONTRACT-INTERFACES.md#resolving-imports-from-sdk-assets) |
| `leancil audit-library` | Kernel-replay and axiom-audit the theorems of a Lean library | [Library audits](CONSUMERS.md#library-audits) |
| `leancil templates` | Generate shared proof templates from extractions of several profiles, or check generated ones | [Generated profile templates](PROOFS-BINDING.md#generated-profile-templates) |
| `leancil lint-exceptions` | Compare modeled throw sites with XML documentation | [Exception documentation lint experiment](#exception-documentation-lint-experiment) |
| `leancil --version` | Print the tool, framework and toolchain versions | [Version](#version) |

`leancil --help`, `leancil -h` and `leancil` with no arguments print the usage of every command. A
failing command exits with `1` and prints on standard error a summary line starting `Invalid:` or
`Error:`, a `Stage:` line naming the failed step and a `Next:` line with the fix to try. `check`,
`verify` and `audit-library` start the summary with `Invalid:`, as does each failed request of
`verify-batch` and `gates`. Every other failure starts it with `Error:`. An unknown option is
an error, as is repeating an option that takes one value.

## Build

`dotnet build Extractor -c Release` produces `Extractor/bin/leancil.exe` on Windows (`leancil` on
other platforms). The managed assembly and package are named `Nethermind.LeanCIL`. To install the
tool globally, see [getting started](GETTING-STARTED.md).

## Version

`leancil --version` prints the tool version (the installed package version, such as
`0.1.0-dev.<stamp>` for a development pack), the LeanCIL commit and Lean toolchain of its
framework, and the `[[require]]` block that pins the matching framework in a [consumer
package](CONSUMERS.md#consumer-proof-packages). A tool built outside a git checkout reports the
revision as unknown.

## Discover and select methods

`leancil list assembly.dll` prints the canonical signature of every method, including overloads
and non-public methods, for copying into `extract`. It reads metadata without executing the
assembly. A listed method is not necessarily supported: `extract` validates its signature, CIL and
reachable dependencies.

Method selectors accept C# type aliases, an optional return type, and an unqualified declaring
type when the result is unique. The four selectors below select the same method:

```text
System.UInt64 Examples.Arithmetic::Add(System.UInt64,System.UInt64)
ulong Examples.Arithmetic::Add(ulong,ulong)
Examples.Arithmetic::Add(ulong,ulong)
Arithmetic::Add(ulong,ulong)
```

- The parameter list is required. Matching is case-sensitive, and an explicit return type must
  match.
- Use `ulong&` for a by-reference parameter.
- An `in` parameter of a virtual, abstract or interface member, including an explicit interface
  implementation, is spelled `ulong& modreq(System.Runtime.InteropServices.InAttribute)`, as
  `list` prints it. The modifier is part of the selector and the recorded signature, so it never
  matches the unmodified `ulong&` overload.
- A `ref readonly` return is spelled the same way, for example
  `System.Int32& modreq(System.Runtime.InteropServices.InAttribute)` in an explicit return type.
- An ambiguous selector fails with the full candidate signatures, ready to copy into the command.
- Artifacts record the resolved canonical signature, so equivalent selectors check the same
  artifact. Selection never relaxes supported-type or instruction validation.

`extract` infers the assembly identity from the DLL's metadata. Add `--assembly Examples` to
require a short name, or a full identity to constrain version, culture and public key token as
well; a mismatch is rejected. Artifacts record the full identity and assembly hash with or
without `--assembly`.

## Extract

```text
leancil extract assembly.dll '[return-type ]Type::Method(parameter-types)' output-directory
    [profile|@profile.json] [--assembly name-or-identity] [--type-argument Type]...
    [--assume-initialized Namespace.Type]... [--reference Lib.dll]...
    [--import Lib.leancil.contracts]... [--import-implementation Lib=path]...
    [--import-sha256 Lib=hex]... [--import-interface-sha256 Lib=hex]...
    [--assume-interface-contract 'Type::Member(parameters)=Module.contract']...
    [--assume-interface-source Module=path.lean]...
    [--assume-interface-effect 'Type::Member(parameters)']...
    [--assume-contracts assumed.json] [--external-effects effects.json]
```

| Option | Meaning |
| --- | --- |
| `profile` or `@profile.json` | Execution profile, the fourth positional argument. The default is `scalar`; see [runtime profiles](RUNTIME-PROFILES.md#profile-selection). |
| `--assembly` | Required assembly short name or full identity; see [above](#discover-and-select-methods). |
| `--type-argument` | A closed type argument of a generic entry, repeated in order; see [referenced assemblies](#extract-from-referenced-assemblies) and [typed imports](TYPED-IMPORTS.md). |
| `--assume-initialized` | A type the caller guarantees completed initialization successfully before invocation; see [initialization assumptions](#initialization-assumptions). |
| `--reference` | A referenced assembly whose bodies are extracted too; see [referenced assemblies](#extract-from-referenced-assemblies). |
| `--import` and `--import-*` | Contract imports; see [contract interfaces](CONTRACT-INTERFACES.md). |
| `--assume-interface-contract` and `--assume-interface-source` | A contract the caller assumes of every implementation of an interface member, and the Lean source that states it; see [assumed interface contracts](CONTRACT-INTERFACES.md#assumed-interface-contracts). |
| `--assume-contracts` | Contracts assumed of methods of the pinned assemblies; see [assumed contracts of the extracted assembly's methods](CONTRACT-INTERFACES.md#assumed-contracts-of-the-extracted-assemblys-methods). |
| `--external-effects` | A manifest [selecting static or interface calls](CONTRACT-INTERFACES.md#selecting-external-effects) for a Lean handler. Examples cover [Monitor locks](CONTRACT-INTERFACES.md#checking-a-c-lock) and [integer field reads and exchanges](CONTRACT-INTERFACES.md#reading-and-exchanging-an-integer-field). |
| `--assume-interface-effect` | An [interface member](CONTRACT-INTERFACES.md#selecting-interface-effects) whose non-null calls can suspend for a handler. |

Build the example assembly and extract a method from it:

```sh run
dotnet build Examples/Assembly -c Release
leancil extract Examples/Assembly/bin/Examples.dll "Arithmetic::Add(ulong,ulong)" artifacts/Add
```

From the repository root, `extract` prints:

```text stdout
Extracted 1 reachable method into artifacts/Add/Extracted.lean
```

The output directory holds:

| File | Content |
| --- | --- |
| `Extracted.lean` | The program: here `arg 0`, `arg 1`, `add`, `ret`, with the exact method signature, metadata, profile and kernel-checked fetch equations. The entry is method zero; reachable managed callees follow in dependency order. Every method, Add included, is defined from its raw definition by [`cil_decoded_method`](PROOFS-BINDING.md#methods-defined-from-their-decoder); extraction refuses a method whose decoder refuses a live instruction. |
| `identity.json` | The manifest: assembly path, identity and SHA-256, entry, profile, assumptions, references, imports and extractor hash. |
| `Symbols.lean` | PDB names and source locations, written only when the assembly has a matching portable PDB. |

Extraction proceeds without symbols if the PDB is missing, cannot be decoded at open time,
or has an ambiguous or mismatched identity. The extractor prefers the embedded portable PDB
over a file beside the assembly. Both forms require one portable CodeView record with a
matching identifier and timestamp. Multiple embedded PDBs or CodeView records are ambiguous,
even if only one CodeView record is portable.

If the extractor cannot read a method's debug information from a matching PDB, extraction
stops. The diagnostic names the PDB, module, method and `MethodDebugInformation` row.
Rebuild the assembly and its portable PDB together before retrying.

`Extracted.lean` also holds raw metadata and an `Extracted.translation_valid` certificate.
Verification requires this certificate to have the exact validator type for the complete emitted
program and kernel-replays it separately from the user proof.
[Extraction evidence](SOUNDNESS-EVIDENCE.md#independently-checked-extraction-evidence) lists what
its validators recompute; raw metadata serialization and transformations outside those checks are
trusted. The per-site validators walk the raw code, reachability mask and emitted code in
lockstep, so a long branch excluded by the profile adds linear checking cost.

`check` and `verify` read the profile from the manifest. Capability prerequisites of a profile
are validated. Instructions unreachable under the fixed profile are emitted as explicit
unsupported placeholders, so artifacts of one profile are invalid for another.

### Initialization assumptions

Methods on types with static constructors are rejected by default; the diagnostic names the type and the flag to pass.
A static constructor that only stores fresh instances of field-less classes into the type's own static readonly fields, as `static T P { get; } = new();` compiles, is the exception.
The created class must be in the same module and have no static constructor unless it is the exact type being initialized, including all generic arguments.
The timing of such an initializer is unobservable, so its type needs no initialization flag ([module initializer](SOUNDNESS-SPEC.md)).
A [closed generic singleton getter](OPCODES.md#closed-generic-singleton-getters) still requires a caller binding for the stored object.
The field appears in both `staticValues` and `opaqueStaticValues`.
Passing `--assume-initialized` retains this requirement and all constructor checks.
If the caller guarantees successful initialization before invocation, record that precondition:

```sh
leancil extract assembly.dll 'Type::Method(ulong)' artifacts/Method --assume-initialized Namespace.Type
```

Repeat `--assume-initialized` for each required type, using its exact metadata name. A type of a
pinned `--reference` is named with that assembly's simple name, as
`--assume-initialized "Namespace.Type, Lib"`. When two references share a simple name, use
the full assembly identity even if only one version defines the static constructor.
The extractor rejects duplicate or ambiguous assumptions and records each assumption under the
declaring assembly's full identity in `initializationAssumptions`. An assumption applies only
to the named type and does not propagate to helper types. It does not execute or prove
initialization, or admit calls to static constructors.

An assumption enables `ldsfld` of the type's static readonly value fields whose value its static
constructor fixes (see [static readonly values](OPCODES.md#static-readonly-values)). Each such
field is recorded in `staticValues` and reported as a caller assumption that it keeps the value
its static constructor stored. A field whose value extraction cannot compute is also listed in
`opaqueStaticValues` and reported as `Unknown static value`; its loads read the caller's static
binding. Fields of references carry the assembly name in both lists. A primitive array field of
the selected assembly is reported as keeping the array its static constructor stored,
with unchanged elements.

The generated Lean source and identity manifest retain the assumptions; `check` reuses them and
rejects conflicting explicit assumptions. Verification binds the manifest hash, prints the
initialization preconditions with the theorem and copies both lists into `verified.json`.

### Extract from referenced assemblies

By default a call into another assembly needs a [contract import](#verify-with-imported-contracts).
To extract the callee's body instead, pin its DLL with `--reference`, repeated per assembly:

```sh
leancil extract App.dll 'App.Application::Direct(ulong)' artifacts/Direct --reference Lib.dll
```

Referenced assemblies are trusted inputs like the selected one
([soundness](SOUNDNESS-EVIDENCE.md#pinned-referenced-assemblies)). Each is recorded in
`identity.json` by relative path, full identity, MVID and SHA-256. `Extracted.lean` names it by
identity only, as an `Extraction.AssemblyPin` holding its `CIL.AssemblyName`, attributed to every
body it supplies. `check`
replays the recorded references and rejects a changed hash or identity. Assemblies resolve only
against this pinned set and the runtime's platform assemblies, so an unpinned reference, a name
pinned under another version, a duplicate identity or a framework DLL passed as a reference fails.
For a public top-level or nested type forwarded by a referenced facade, pass both the facade DLL and its defining DLL
with `--reference`. Lean checks the `ExportedType` name, destination `AssemblyRef` and public `TypeDef`.
One assembly cannot be both a typed import and a reference.

A referenced assembly's static methods are admitted as direct `call` and `ldftn` targets, and its
structs and interfaces as layouts and [constrained dispatch](OPCODES.md#constrained-struct-calls),
including static flag getters that fold a branch. A struct of the selected assembly may implement
a referenced interface or rely on its interface-level bodies, and a closed generic struct of
either assembly may receive a static slot. Its generic methods, the static methods of its generic
classes and the methods of its closed generic structs are specialized from its own metadata, so
their bodies stay attributed to its pin. A closed generic struct such as `Lib.Pair<ulong>` is laid
out from the assembly that defines it, and its type arguments may be value types of the selected
assembly or of any pinned reference, in either direction. Reference-type arguments, reference
fields and layout cycles are rejected, as is `calli` in a referenced assembly.
Under a qualified [initialization assumption](#initialization-assumptions), both assemblies
can read the reference's static readonly values and call methods of the initialized type.
Static primitive arrays and RVA data remain restricted to the selected assembly.
A closed entry type argument may name one of its structs as
`Namespace.Type, Assembly`, by simple or full assembly name:

```sh
leancil extract App.dll 'App.Application::Size(ulong)' artifacts/Size --reference Lib.dll \
  --type-argument 'Lib.Cell, Lib'
```

A member of a generic type can be the entry.
`--type-argument` lists the method's own type arguments first, then the declaring type's, outer type parameters before inner ones as ECMA-335 numbers them; the selector names the open definition:

```sh
leancil extract App.dll 'App.Algo`1::Run(ulong)' artifacts/Run --type-argument App.Gas
leancil extract App.dll 'App.Codec`1::Encode(ulong)' artifacts/Encode --type-argument App.Wide
```

An instance method of a closed generic struct takes the address of the caller's struct as its receiver, as a struct's instance method does.
An instance method of a closed generic class, such as `Codec<Wide>.Encode`, takes the object reference its caller supplies.
See [closed generic class receivers](SOUNDNESS-RUNTIME.md#closed-generic-class-receivers) for what such a receiver admits.
Either is specialized at its owner's arguments, as entry and as callee, so a runtime type test on an argument folds and a static abstract call resolves for that instantiation.
Closed generic entries accept supported `Span<T>` and `ReadOnlySpan<T>` parameters and return types, including `in` parameters.
Their type arguments remain part of the extraction identity; typed contract imports retain their own signature restrictions.

## Report extraction blockers

`leancil blockers` runs admission, the validation `extract` performs, over an explicit list of
method and profile pairs, and reports everything that blocks each one instead of stopping at the
first failure. Entries share the manifest's pinned assemblies and debug symbols. Each entry
validates its own profile and type arguments, and the extractor restores specialized call operands
before checking the next entry. The command checks no proofs and keeps no extraction artifacts.

```sh
leancil blockers assembly.dll --manifest blockers-manifest.json [--output blockers.json] \
  [--assembly name-or-identity] [--reference Lib.dll]... [--import Lib.leancil.contracts]... \
  [--import-implementation Lib=path]... [--import-sha256 Lib=hex]... \
  [--import-interface-sha256 Lib=hex]...
```

The manifest lists the entries and the settings shared by all of them:

```json
{
  "initializedTypes": ["Namespace.Type"],
  "references": ["Lib.dll"],
  "imports": ["Other.leancil.contracts"],
  "importSha256": { "Other": "implementation sha256" },
  "importInterfaceSha256": { "Other": "interface digest" },
  "entries": [
    { "signature": "Type::Method(ulong)", "profile": "scalar" },
    { "signature": "Type::Method(ulong)", "profile": "@profiles/x64-v3.json" },
    { "signature": "Type::Size()", "profile": "scalar", "typeArguments": ["Namespace.Pair"] }
  ]
}
```

| Manifest key | Meaning |
| --- | --- |
| `entries[].signature` | A method selector, as for `extract`. |
| `entries[].profile` | A profile name or `@file`, resolved against the manifest's directory. |
| `entries[].typeArguments` | An optional key that applies `--type-argument` to that entry. |
| `initializedTypes` | Applies `--assume-initialized` to every entry. |
| `references` | Pins referenced assemblies for every entry, as `--reference` does; paths are relative to the manifest. |
| `imports`, `importImplementations`, `importSha256`, `importInterfaceSha256` | Contract imports for every entry, as the `--import`, `--import-implementation`, `--import-sha256` and `--import-interface-sha256` options of `extract`; paths are relative to the manifest. |

A sidecar beside the assembly is discovered as `extract` discovers it. If one is added there while the
command runs, the command fails with `Extraction batch input changed` and writes no report.
`--assembly` has its `extract` meaning. Any other manifest key is rejected.

The report goes to `--output`, by default `blockers.json` next to the manifest, and a short
summary goes to standard output. The command exits with `0` whenever the report is written,
whatever the entries' status. Each entry has one status:

| Status | Meaning |
| --- | --- |
| `admitted` | `extract` succeeds: an entry with no blockers is extracted in memory to confirm it, and no file is written. |
| `blocked` | At least one blocker is listed. An entry the selector resolves but `extract` rejects by its shape, such as a member of an open generic type, is `blocked`, and its definition is analysed as an entry. |
| `notChecked` | Nothing was analysed, for the reason given: a selector that matches no method or several, a malformed type argument, an unknown profile, or an assembly, import or assumption that fails before any method is checked. |

An admitted entry lists its extracted methods in `decodedMethods`; the extraction defines each
from its decoder. A reachable method whose decoder refuses a live pc blocks its entry: the
blocker's site names that method, the IL offset and instruction, and its message the pc and why
the decoder refuses it (an opcode the decoder has no form for, or a call or construction whose
operand and prefixes the decoder cannot bind). Dead pcs decode to holes carrying their raw opcodes.

Each blocker is one unsupported construct (instruction, call, type, layout, method metadata or
static constructor). It lists every site, with method, IL offset, instruction and the PDB source
location when one is present, and every affected entry with the call chains from it to those
sites. A chain lists its methods as indexes into the report's `methods` table, which names each
method once.

- A condition found by two checks, such as an entry's modifier and the type that carries it, is
  reported once, by the more specific check.
- A rejected signature, receiver, static constructor or entry shape does not stop the analysis:
  the body and callees behind it are checked and their blockers reported. Only a method without
  IL to analyse, or a body whose control flow cannot be analysed, ends its branch, and that
  blocker's message names what was not analysed behind it.
- Only code reachable under the entry's profile is checked, so a branch excluded by a constant
  `IsSupported` is never reported.
- An admitted entry is only extractable; verifying it needs a proof.

### Locate a compiled blocker

The [source analyzer](CONSUMERS.md#matching-warnings-to-compiled-methods) reports warnings
against the C# declaration it checks. A compiled blocker may belong to a callee in another
assembly. Each `blockers[].sites[]` identifies the affected assembly by `assemblyIdentity`,
`assemblySha256` and `mvid`, the defining MethodDef by `methodToken`, and the instruction by its
`ilOffset` in bytes. Generic specializations use the original MethodDef. If extraction cannot
attribute an offset to a method, the site names the entry with no offset or location.
The report's top-level `symbols` describes only the selected assembly.

For each site, `symbolStatus` describes the symbols of that site's module. The reader checks
every sequence point in the method, including hidden points and later document changes.
An unreadable method's debug information is reported against that method with no IL offset,
including constructors inspected during static initialization checks.

| Status | Meaning |
| --- | --- |
| `matched` | The last visible sequence point at or before the instruction has a unique location. |
| `missing` | The module has no embedded PDB and lacks a portable CodeView record or an adjacent PDB. |
| `stale` | The PDB identity differs from the module's CodeView record. |
| `unreadable` | The PDB or location could not be read, or an embedded PDB lacks a portable CodeView record. |
| `unpinned` | The method lies outside the pinned assemblies. Its `assemblySha256` is `null`. |
| `ambiguous` | The module has competing debug records or multiple documents with the same recorded path. |
| `noInstruction` | The blocker names method metadata without an IL offset. |
| `noVisiblePoint` | No visible sequence point precedes or coincides with the instruction. |

Only `matched` provides `source` and `sourceSpan`. Use `source` for display, such as
`Shared.cs:12:9`. To navigate, identify the document by the portable PDB's `pdbId` (hexadecimal
content ID) and `documentId` (one-based Document row). Use the full recorded `sourceSpan.path`
with the build's source-root mapping. Leave a path unresolved if it maps to several files.
Never select a file by basename. When present, `checksumAlgorithm` is the PDB hash algorithm
GUID and `checksum` is the hexadecimal digest of the original file bytes. For example,
`8829d00f-11b8-4213-878b-770e8597ac16` identifies SHA-256. Hash the local file with that
algorithm before highlighting the range. Treat missing or unsupported checksums as
unconfirmed and discard a location on a mismatch.

The span's `ilOffset` names the sequence point, which can precede the failing instruction.
Its `startLine`, `startColumn`, `endLine` and `endColumn` are one-based with an exclusive end.
Locations help readers navigate the source. Admission and verification use the compiled code.

## Check

Check that the generated files still match the assembly and extraction settings:

```sh run
leancil check artifacts/Add
```

`check` prints:

```text stdout
Valid: extraction artifacts match the assembly and recorded settings.
  Assembly: Examples, Version=1.0.0.0, Culture=neutral, PublicKeyToken=null
  DLL: Examples/Assembly/bin/Examples.dll
  Entry: System.UInt64 Examples.Arithmetic::Add(System.UInt64,System.UInt64)
  Profile: scalar (scalar, 64-bit, little-endian)
  Reachable methods: 1
  CIL: artifacts/Add/Extracted.lean
  Manifest: artifacts/Add/identity.json
  Matched: assembly identity and SHA-256, extractor SHA-256, configuration, metadata and regenerated CIL.
  Symbols: matched the PDB
```

Paths under the current directory are displayed relative to it; paths outside it remain absolute.

`check` reads the assembly path, method and profile from the manifest, regenerates the extraction
in memory, and compares it with the saved files without overwriting them. It runs no Lean.
`extract` and `new-proof` write negative integers with an ASCII minus sign regardless of the
system's number format.
The bytes of `identity.json` must match the regenerated UTF-8 manifest exactly, including the
absence of a byte-order mark. Each verification certificate records the SHA-256 returned by the
integrity check. Every check for that request must accept the same digest. Consumer compile checks
stage the generated Lean source and import sources pinned by that manifest.

| Option | Meaning |
| --- | --- |
| `--assembly-path path/to/Examples.dll` | Use a DLL that moved. Assembly paths are stored relative to the artifact directory; the DLL's identity and content must match the manifest. |
| `--assembly name-or-identity` | Require that assembly name or identity, as for `extract`. |
| `--format json` | On success, print a JSON object with the accepted manifest's lowercase `identitySha256`. |
| `--import-implementation`, `--import-sha256`, `--import-interface-sha256` | Override a recorded import's path or pin; see [contract interfaces](CONTRACT-INTERFACES.md). |

`check` replays the recorded `--reference` assemblies and rejects that option. A changed assembly
or extractor, or a saved file that differs from the regenerated one, fails at the
`extraction integrity` stage; run `leancil extract` again. A manifest whose `schema` is not `3` is
rejected the same way.

## Deep verification

`leancil verify extraction-directory --deep-checks digests.sha256` jointly checks the proof,
extraction certificate and image binding theorems in one audited environment. The option also
works with `--proof-root`. Supply a sha256sum file containing the selected assembly and every
reference pinned by the extraction:

```text
<64 hexadecimal digits>  path/to/App.dll
<64 hexadecimal digits>  path/to/Library.dll
```

Paths are relative to the digest file. Each supplied file is read and checked against its stated
digest before Lean preparation. Missing pins, malformed records and mismatching digests fail as
arguments. The verifier retains the checked bytes and matches pins after any required extraction
rebuild. Each request must explicitly supply the option; saved verification settings contain no
deep-check input. Batch verification, gates, watch and workspace reject the option.

The report lists fourteen binding facts. Default verification lists them as `trusted` and performs
no image binding work. Deep verification reconfirms `body-bytes`, `metadata-rows`, `static-data` and the
digests of pinned images, and `member-links` when the evidence carries MemberRef links into supplied
images. For RVA fields the audit reads the field signature, packing, class
size and relative virtual address, then compares the entire byte range in the mapped section.
Constructor-initialized fields must have no RVA.

`body-bytes` and `metadata-rows` cover the extracted methods followed by all managed declarations.
The theorem audit requires both lists in this order, including the getter declaration carried by `Throws.Percent(uint)`.
`static-data` checks the executable methods' static sites.
If any method or declaration names an assembly without a pin, these three facts are `not covered` and the report names each missing identity.

A bound exception constructor carries rows of the runtime's System.Runtime facade and of System.Private.CoreLib, and `identity.json` pins neither.
The facade is the runtime pack's `System.Runtime.dll`, whose .NET 11.0.0 Windows x64 SHA-256 [the managed constructor evidence](SOUNDNESS-EVIDENCE.md#folded-instruction-patterns) gives with CoreLib's.
Listed in the digest file, the facade is read as a platform image, and its forwarding of System.Object makes CoreLib an image the audits need.
Without a CoreLib image, `body-bytes`, `metadata-rows`, `static-data`, `object-fields`, `generic-constraints` and `public-key-tokens` are `not covered`, and each reason names CoreLib's identity.
The Windows x64 CoreLib image alone requires 4,452 page proofs.
Budget for kernel replay and whole-table checks even after the image module compiles.
Whole-table resolution of generic constraints and type names can exceed the available memory on large images.
No binding fact is reconfirmed if the joint audit runs out of resources.
The reference assembly `ref/net11.0/System.Runtime.dll` has the facade's identity but not its rows.
Supplied in the facade's place, it fails `public-key-tokens` while that module builds, because it lacks the AssemblyRef row the carried facade slice holds.

To check `object-fields`, add the platform reference assembly used at compilation, such as
`ref/net11.0/System.Runtime.dll`, to the digest file. The audit resolves the version, culture
and public key token of the core scopes in the certified method evidence. In the corresponding
image it finds the public `System.Object` class and checks the flags of each field the class
declares. A facade that forwards the type also needs the destination image in the digest file.
The audit follows the exact assembly reference recorded in each forwarding row. Static fields are allowed. An instance field fails verification even when the supplied
image matches its stated digest. Without the required platform image, `object-fields` has
status `not covered`.
A carried slice without a core library reference, such as a CoreLib row of a bound constructor, is its own core scope, and only its image shows that it is a platform assembly.
Without that image, `object-fields` is `not covered`.

For a selected `System.ValueTuple<T1,T2>` or `System.ValueTuple<T1,T2,T3>` layout, the same
option checks `value-tuple-field-order`. Supply the defining image or the complete forwarding
chain for each tuple's own System.Runtime reference. The audit checks the generic parameter
slots and reads the instance fields in declaration order: `Item1` has type `T1`, `Item2` has
type `T2` and `Item3` has type `T3`. The object and each tuple can have different forwarding
destinations. A missing tuple destination leaves this fact uncovered. Runtime byte offsets remain a layout assumption.

For `platform-type-kinds`, supply the defining assembly and any intervening facades for every
external type in the extraction's platform table. Lean checks each scoped type's flags, base
and generic arity against its TypeDef and GenericParam rows. A missing assembly leaves the
fact uncovered. A conflicting supplied definition fails verification even when another assembly
is missing.

For `enum-underlying-types`, supply the assemblies that define the selected enums and any
facades that forward them. Lean follows the scoped name, including the enclosing type for a
nested enum, and reads the integer signature of the defining row's instance field `value__`.
An extraction with no enum or a missing destination reports `not covered`. A supplied
definition with the wrong storage code fails verification.

For `layout-content`, Lean locates each supported struct by the namespace and simple name at
each level of its declaration in the pinned image. It checks sequential or explicit layout,
packing, declared size, instance field order, field signatures and explicit offsets. It reads
integer fields and enum storage, and resolves a struct field to its unique layout index by
assembly and declaration, even when another struct has the same size. Lean checks the runtime
attribute constructor and argument blob for an inline array's repeat count and for the
parameterless `IsReadOnlyAttribute` marker on a readonly struct. The certified
extraction uses those same raw layouts to compute sizes, alignments and offsets for its
architecture. An empty selection, imports, missing images, or structs with unhandled fields,
generics, attributes from other runtime versions, unknown attributes or interfaces leave
the fact `not covered`. A conflicting supported layout, a duplicate supported attribute or
a malformed payload fails the audit.

For `imported-layouts`, pin the implementation image for every selected layout under the digest
the import records. With no selected layouts or any missing pin, the verifier skips this check
and reports `not covered`. With all the pins, Lean reconstructs each supported layout from its
TypeDef. A struct field index refers to the layout list for its slot. Lean checks the physical
layout even when the struct implements interfaces. The slot must omit those interfaces.
The extraction certificate equates a slot's published layouts with its selected layouts, so
the check covers both. Other limits of `layout-content` still apply. A conflicting supported
row fails the audit even if another declaration is unsupported.

For `dispatch-catalogs`, supply the method images and the images defining the classes they
test. For `isinst` and `castclass`, Lean reads the token at the original instruction offset.
A TypeDef names a class in the method's image. For a TypeRef, Lean follows enclosing TypeRefs
to the AssemblyRef, then locates each named TypeDef in the pinned defining image.
For a virtual class slot declared in the calling module, supply every assembly whose classes
can be receivers in the extraction. Lean follows TypeDef and TypeRef parents across the pins,
including forwarded declarations, and checks each descendant's methods and local interfaces in
its defining module. Every reachable target must select the implementation for that receiver.
The catalog reads the core assembly scope for primitive parameters and results from the image.
At the supported System.Runtime scope, a string and a byref to a string retain their reference
type. A changed core AssemblyRef version disagrees with the original numeric slot signature.
For generic methods, the catalog checks the signature, including byrefs, and the ordinal, flags
and constraints of each type parameter. A method parameter or primitive can appear inside
nested generic classes and interfaces. For example, in `IScale<Box<ICode<U>>, T>` the audit
checks all three definitions, their arities and the order of their arguments. Supply the
defining and forwarding images for every referenced head.

Missing pins, constrained calls, unsupported constraint types, interface dispatch, external slot operands,
additional metadata modules and unsupported signatures leave the fact `not covered`. Conflicting
class identities, supported catalogs or target tables fail verification.

For `generic-constraints`, Lean first checks that the GenericParam rows of every pinned image
are sorted by coded owner, even when no generic parameters are selected. A decreasing owner
fails the run with `unsortedTable 42` and the first offending row number. A successful check
of this order alone leaves the rest of the fact uncovered.

Lean locates each selected method and its declaring type in the
pinned image. It compares each parameter's ordinal, flags and complete constraint list,
including nested reference types in pinned generic interface constraints. For value-type layouts
it compares the direct interface implementations. A local interface such as `IClosed<Box<int>>`
can witness a selected instantiation of `where T : IClosed<Box<U>>`. When a struct
has primitive type arguments, Lean reads its own parameter declarations and substitutes those
arguments at the positions specified by the interface signature. A conflicting declaration fails
the check. An extraction with no generic selection, an import, an unsupported layout argument
or an unsupported constraint signature reports `not covered`.
So does a selected method of an assembly without a supplied image, such as a CoreLib method of a bound constructor.
A constraint names a forwarded interface, such as `System.Numerics.IBinaryInteger<T>`, by the scope of its TypeRef.
The audit follows the forwarders only to check the kind and arity of the defining TypeDef.

For `public-key-tokens`, include the image for each direct assembly reference of the selected
assembly and its pinned references. Lean reads each physical AssemblyRef, compares the tokens
carried by the extraction with those rows, and computes each publisher token from the full key
in the referenced image. The name, version and culture must also match the defining Assembly row. An empty definition key denotes an unsigned assembly. A missing
target leaves the fact `not covered`. The report records additional images
used for this check with role `reference`.
Each AssemblyRef row the evidence carries must also be the row of the image of its slice's assembly, which need not be a pin: a bound constructor carries its System.Runtime facade unpinned.
A pin or carried assembly without a supplied image leaves the fact `not covered`.

For `member-links`, Lean resolves each MemberRef link the evidence carries again from the images.
It reads the MemberRef row in the source image and follows its parent TypeRef, TypeDef or generic
TypeSpec through the pinned AssemblyRefs and forwarders to the defining TypeDef. The linked MethodDef
or Field row must be a member of that TypeDef, must not be compiler-controlled, and must have the
MemberRef's name, kind and signature. Signature types are compared by their defining TypeDef, or by
their scoped name when no supplied image defines them. A conflicting link fails the check. An
extraction without MemberRef links, a link into an assembly without a supplied image, or a
signature the audit does not read, such as a function pointer, leaves the fact `not covered`.

The following links remain trusted as general claims about the physical images.
The extraction checker validates uses against the carried metadata, and individual deep checks can establish particular cases.

- A TypeRef resolves to the stated TypeDef in the named slice, including any ExportedType forwarder through the stated facade.
- A Field or MethodDef belongs to the stated declaring TypeDef.
- A nested TypeDef points to the correct NestedClass row, identifying its enclosing type.
- A TypeDef or MethodDef points to its first GenericParam row.
- A MemberRef in a managed declaration resolves to the stated definition. The separate `member-links` check covers executable method evidence.

A fact is reconfirmed exactly when a theorem stating it passed the joint audit. Supplied images that no
pin or checked claim uses are listed as unused and not covered. Successful reports include the
digest file hash, StrictBinding source key and Lean toolchain. Unchecked facts remain assumptions.

Generated image modules hold checked SHA-256 theorems.
Each page packs at most 4 KiB into a number assembled from literals of at most 256 bytes.
Both hashing and image reads select the same 64-byte chunks from those pages.
The kernel checks each page's hash state against the next page's input.
An image association theorem ties each pinned identity to its image.
For whole-column scans, Lean reads groups of at most 64 consecutive metadata rows from the pinned bytes and decodes each cell in row order.
Type and forwarder lookups can exclude rows by a two-byte name prefix. Each candidate still requires a full name and namespace match.
`StrictBinding.BodiesBound` relates the method evidence to the bytes at the offsets decoded from the PE container and MethodDef rows.
`StrictBinding.MetadataRowsBound` checks each metadata block the evidence carries against the
pinned image its identity names: its table header, Assembly row, table rows and `#Strings`,
`#Blob` and `#US` entries are the image's, with MethodDef RVAs zeroed, under one numbering of the
`#Strings` and `#Blob` offsets per heap for the table rows and another for the Assembly row. The
block's identity must be the image's, its key token must be the token Lean computes with SHA-1 from
the public key in the image's Assembly row (none for an unsigned assembly), and the core library a
slice names must be an AssemblyRef row of a neutral core library with its publisher's token. The
links, the `#GUID` heap, the `Module` table and the RVAs of MethodDefs outside the evidence are not
part of that check. Lean checks both facts in pages of about 250 methods, with at most eight
pages per fact. The kernel verifies that the recorded image layouts equal the result of decoding
the pinned images. The body, metadata, member-link and static-data checks reuse those layouts and
read the original image bytes. A separate lemma checks each distinct Assembly block once. These
theorems join the extraction certificate and the selected proof for kernel replay, expected-type
checks and axiom checks. Source, artifact, identity and toolchain guards run before successful
publication.

A failed request produces no successful certificate. Once selection and pin matching succeed,
its failure report includes all facts and matched images. A named rejected binding theorem marks
only its own subject `failed`; this means the check was rejected. Unclassified build/replay,
resource and integrity failures leave subjects `not covered` with the failure stage and diagnostic.
Every fact other than `body-bytes`, `metadata-rows` and `static-data` evaluates its check when its module builds, to state the coverage argument.
A check that rejects the supplied images stops that build, before any kernel replay, and the report marks its fact `failed` with the check's error.
Selection, digest parsing, pin matching and full-import preflight failures precede the attempt
and have no binding payload. A failed attempt never reports a fact as trusted or reconfirmed.

The image decoder supports metadata tables through `0x2C`, without pointer or edit-and-continue
tables, and the `#~`, `#Strings`, `#US`, `#GUID` and `#Blob` streams. Unsupported image structure
rejects the request. A deep request reuses the generated modules of an earlier successful request
in the same certified environment, with the same StrictBinding sources, toolchain, pins and
generated sources, which hold the image bytes, and the same bytes of every compiled module they
import, transitively, outside the Lean toolchain: the extraction, StrictBinding and `CIL`
modules. It skips their build and kernel replay but still audits every deep theorem's type and
axioms against the current extraction. Under `--proof-root` the key also binds the certified
library.

## Start a proof

Write a starting proof of an extraction's entry method:

```sh run
leancil extract Examples/Assembly/bin/Examples.dll "Loops::Countdown(uint)" artifacts/Countdown
leancil new-proof artifacts/Countdown Proofs/Countdown.lean
```

`new-proof` prints on standard output:

```text stdout
Wrote Proofs/Countdown.lean: a starting proof of System.UInt32 Examples.Loops::Countdown(System.UInt32)
  Holes: 8 obligations, 0 paths not outlined (each `sorry`; verify rejects the file until none remain)
  Next: leancil verify artifacts/Countdown --proof Proofs/Countdown.lean --goals prints the goal at each hole; fill them, then verify without --goals
```

`new-proof` reads only the extraction directory and first runs the comparison of `leancil check`,
so a stale or edited extraction is refused at the `extraction integrity` stage. It never replaces
a file: when the proof path exists, it exits with `1` and writes nothing. The same extraction
always gives the same file, byte for byte. The file imports the extraction's keyed module,
`Extracted.KEY` (see [Editor workspace](#editor-workspace)), so it opens in the editor once
`leancil workspace` selects the method, and `verify` accepts that import for this extraction only.

The file states `ExampleProof.correctness` as a `CIL.Safety.Ensures` theorem over the method's
parameters, named as in the PDB, and checks it with `#print axioms correctness`. A `bool`
parameter is a `Bool`, a narrow integer a `BitVec` of its width, and a `bool` result the `Bool`
its returned word encodes. Every place the author must decide something is a `sorry`, each with a
one-line comment saying which obligation it is. Wherever the outline splits a proof on a test,
each side that returns steps to its own return and leaves its own postcondition, commented with
the side or values it is for. In the `Holds` theorem of a callee that tests its arguments, each
returning side is stepped and leaves what `post` states of the result, and each throwing side is
closed from `pre` by `cil_loop_obligation`. The outline handles these shapes:


- `Precondition` and `Postcondition` are definitions to replace with the specification. The
  theorem assumes the precondition and promises the postcondition of the returned value. For a
  method that takes references, spans or arrays, or that calls a helper from a frame of integer
  locals, the postcondition also covers the caller's memory before and after. Each definition the
  author fills (`Precondition`, `Postcondition`, `invariant`, `measure`, a `footprint` hole and a
  helper's contract stub outside a loop) is under `set_option linter.unusedVariables false in`,
  since a specification rarely names every binder the theorem fixes. The header names each C#
  parameter bound under another name, such as `values` as `values1`.
- A method without a loop is stepped by `cil_checked_steps` when its body is arithmetic on 32- and
  64-bit arguments or a total bit count (`Log2`, `PopCount`, `LeadingZeroCount`,
  `TrailingZeroCount`), leaving only the postcondition. A signed or unsigned checked `+`, `-` or
  `*` is split with `by_cases fitsN` on whether its integer result fits. The fitting side steps
  with `checkedValues_add_unsigned_i32`, `checkedValues_add_signed_i32` or their siblings; the
  overflowing side throws and is closed from the precondition by `cil_loop_obligation`.
  An integer literal can appear on either side. State bounds with ordinary integer literals,
  such as `x.toNat + 1 < 2 ^ 32` or `-2 ^ 31 ≤ x.toInt * 17 ∧ x.toInt * 17 < 2 ^ 31`.
  A conditional branch on words the body computes from its arguments, signed or unsigned, is split
  with `by_cases branchN` on its condition; a body splits into at most eight returns. A literal in
  a split's condition is in the form default `simp` leaves it, such as `count = 0#32` or, in a
  signed comparison, `value.toInt < (-1)`, so the split's fact rewrites a simplified goal without
  restating it. A body that also takes up to three `bool` arguments and tests nothing else is
  split with `cases` on each.
- An `int[]`, `uint[]`, `long[]` or `ulong[]` parameter, alone or beside a class instance, is an
  `ArrayView` with a list of its elements. The theorem assumes the view validates, has its element
  type and holds those elements in its storage span, `SpanContents initial values.storage`. A
  method returning `values[index]` for an `int` argument `index`, read by `ldelem` or through a
  static helper whose body only returns `ref values[index]`, is split with `by_cases valuesBound`
  on whether the index is below the number of elements; a null array has none, so the bound alone
  excludes it. The in-bound side steps through `SpanContents.array_load`, and the helper's call
  through a contract proved from its body, leaving the postcondition. An index outside throws, a
  hole the precondition closes. Straight-line bodies over objects can also store the array in a
  field and read an element (see the word-array item below); unsupported combinations leave a
  `not outlined:` hole.
- A loop over an array indexes it with an `int` local tested against `values.Length`, which throws
  on a null array. `Precondition` is therefore generated as `values.reference ≠ .null ∧ sorry`
  under a comment saying why, leaving the `sorry` for what else callers guarantee. The proof
  destructures the array into `valuesBase` and `valuesLength` before the loop and closes the null
  case from `Precondition`; with the conjunct removed that case fails with
  `Precondition must exclude null`. The cutpoint takes `valuesLength`, which a valid array keeps
  below `2 ^ 31` (`SpanView.length_bounded` of its storage span). A read of `values[index]` steps
  through `array_load` of the storage span's contents and loads `valuesElements[index.toNat]`. For
  an array the loop stores into, the theorem gives authority over its storage span, `footprint` is
  that span's, and a store of `values[index]` steps through `arrayElement_of_access`. Each access
  leaves its index bound, and a store its write authority and footprint entry, to
  `cil_loop_obligation` from the author's definitions. A method storing into one of several arrays
  is refused.
- A method with a loop gets its loop state, a cutpoint derived from its control flow, and
  `invariant` and `measure` definitions. A method that takes a reference also gets a
  `footprint` to replace: the caller memory the loop may write, which the loop state carries. The
  proof applies `invoke_loop_satisfies`, steps the entry to the first loop head, splits the
  iteration where the body branches, and leaves the obligations the loop tactics tag: `invariant`
  and `measure` where an iteration continues, `postcondition` where it returns, and `precondition`
  at a call. A comment at the iteration names what its holes follow from: `holds`, the invariant
  at the loop head, `assumed`, the precondition, and the fact of each test taken, such as `guard`.
- For a zero-based sum of 32- or 64-bit words, `new-proof` can fill both definitions and prove
  the loop obligations. An indexed loop starts its index and accumulator at zero, tests
  `index < values.Length`, adds `values[index]` with wrapping arithmetic and increments the
  index by one. The invariant bounds the index and equates the accumulator to the visited
  prefix folded with `(· + ·)` from zero. The measure counts the elements left. A loop that
  adds the first element of a nonempty read-only span and advances by `Slice(1)` instead keeps
  the accumulator plus the unread sum equal to the original sum. The span can be an argument,
  a local copy or a view of a whole array. In both forms the loop returns the accumulator.
  Lean checks the invariant on entry and on each step, the strict decrease and the result
  at exit. Supply the precondition, postcondition and proof of the postcondition. At the
  return, `holds.2` gives the full fold for an indexed loop and `holds` gives the span sum.
  Other updates, tests and strides keep manual obligations.
- An object local of a loop, such as a list walk's `node`, is a `ManagedReference` of the loop
  state, and the cutpoint's frame names its slot from the state. A null test of it splits the
  proof with `cases node`, leaving a hole for the liveness of the instance it holds. An identity
  test against another object splits the proof with `by_cases branch1 : ...`. A load of a
  reference field into it is a `not outlined:` hole.
- A loop's test of a 1- or 2-byte struct field splits on the word its load zero-extends, such as
  `(scanStopped.setWidth 8).setWidth 32 = 0`.
- A 4- or 8-byte store in a loop through `Unsafe.Add` of a reference argument by an `int` index,
  before any other store of the iteration, is stepped from three side conditions: write authority
  over that element at the iteration's memory, the index below `2 ^ 31` and the element within
  `footprint`. `cil_loop_obligation` proves each from the invariant, precondition and footprint
  the author writes, by `omega` over their conjuncts or from a `Filled` or `Writable` fact
  covering the element. Each is a hole while any of those definitions is `sorry`, and an error at
  the write once they are written and do not imply it.
- A loop over a `Span<T>` of 32- or 64-bit integers that stores `span[0]` and continues with
  `span.Slice(1)` keeps the span as a `WritableSuffix`. Its `WritableSpan` holds the view's checks
  and `SpanWritable` authority in the caller's memory and no fact about its contents, so the
  caller need not have initialized it. The loop splits on the remaining length with `cases`. The
  store, before any other store of the iteration, steps through `frame.write_span_head`, which
  names the element's address, and `Slice(1)` through `WritableSpan.tail`. The span's bytes are
  its `footprint`, and the theorem assumes `SpanWritable` over them. A read of the written span
  is a `not outlined:` hole.
- Passing that span to a static `(Span<T> target, T value)` callee whose body only stores `value`
  into `target[0]` gives the callee a proved contract over the span's bytes. The outline lends it
  the span through `WritableSpan.lend` and names `WritableSpan.covered` and `below` for the call's
  footprint side conditions; the invariant then extends the prefix with `Filled.extend`. Such a
  callee outlined on its own is stepped through `WritableSpan.write_head`; an empty span throws
  there, a hole the precondition closes. Any other write to a span outside a loop is refused.
- The span such a loop reads or fills may be a local, `ReadOnlySpan<T> rest = values` or
  `Span<T> rest = values`, assigned once before the loop from a span argument or from the whole of
  an array argument. The local's suffix is the loop state, and the cutpoint's frame names its slot
  from the state, since the entered frame holds the null span there. A copied span argument is
  checked as when the loop slices the argument itself. An array spanned this way is not
  destructured: the loop starts from `values.span false` or `values.span true`, the span
  `step_arraySpan_whole` pushes, checked by `CheckedSpan.of_array` for a read and by
  `WritableSpan.of_array` for a fill, whose authority and `footprint` are the array's storage
  span. A null array converts to an empty span, so the precondition need not exclude it. A local
  assigned anything else, or an array also read other than through the local, is refused.
- Loops in sequence are bound in pc order (`loop`, `loop2`, ...), each with its own cutpoint,
  `invariant` and `measure` (`header2`, `invariant2`, `measure2`, ...). The path leaving one loop
  for the next loop's test enters that loop through `loop_terminates_then`, leaving its invariant
  at its first head, and that loop's iteration follows. A loop nested in another is refused.
- A call in the loop gets a `MethodContract` for the callee, with `pre` and `post` to replace, and
  a `Holds` theorem that steps the callee when it is arithmetic on its arguments. A callee of
  words that tests them and returns or throws on each side is split with `by_cases` on each test.
  A call whose callee returns a value is crossed with `cil_loop_call keeping`, so the next loop
  state names its result `output` whatever `post` states. A callee that only stores a word
  argument through a reference argument gets the contract its body meets, proved: it requires
  write authority over that word before the call and states the word's contents after it. When
  the loop passes it `Unsafe.Add` of a reference argument by an `int` index, the element is named
  with the three side conditions of a store, its authority stated at the caller's memory, and
  they close the call's precondition. A callee over objects whose body a straight-line outline
  steps (see below) gets the contract read from its body instead, proved, leaving only its
  precondition at each call.
- A struct instance method binds `this`, a reference to the caller's struct, as a `Reference`
  named for the struct, such as `counter`. A straight-line body over its scalar fields and word
  arguments is stepped. Each field it reads first gets a binder for its value on entry, such as
  `counterValue`, with `Contents` of the field's address (`counter`, or `counter.element 1 8` at
  offset 8) in the statement. Each written field gets `Writable` authority, and the result
  promises `Confined` to those fields. Fields of 1, 2, 4 and 8 bytes use their stored width,
  including signed extension on loads and truncation on stores. Repeated stores, and reads between
  stores, are stepped. The postcondition receives the final field contents. Overlapping fields are
  not outlined.
- A struct receiver loop over 64-bit fields with one conditional back edge and no local homes
  gets a `State` recording field values, contents, write authority and confinement. Its outline
  steps each path and leaves the invariant and postcondition to the author. When the loop tests
  a field for nonzero before a straight-line iteration that writes it once as `field - 1`,
  the outline uses the field's `toNat` as its measure and proves the decrease. Other receiver
  loops leave the measure and decrease proof to the author.
  Scalar arguments and results must be 64-bit; void returns are also supported. Narrow fields and
  frame-owned locals in receiver loops are refused.
- A struct value argument binds a fixed-size byte vector, including padding, and is passed as an
  aggregate scalar. Straight-line outlines step parameter homes and nested aggregate locals,
  including initialization, field addresses, loads and stores. Aggregate parameter homes and
  nested aggregate locals inside loops are not outlined.
- An instance of an admitted class is a `Reference`. An instance method binds `this` under its
  class's name in lower case, such as `account`, or as `receiver` for a compiler-generated class.
  A parameter with a name the outline uses for something else, such as `held1`, the class `Account`
  or a library theorem, is bound as `argument` and its position instead. The statement assumes
  `LiveObject initial account`, `Readable` of each field of each object that the body or a callee
  it steps reads, and `Owned` of each they write, using the field views the extraction emits in
  `Extracted.Classes` (see [Frame class instances](PROOFS-CONTRACTS.md#frame-class-instances)). An
  object the body loads from a reference field is a further binder, such as `nodeNextTarget`, with
  the premise that the field holds it. A method that writes a field promises
  `Confined footprint initial final`, with `footprint` listing the written fields. The body is
  stepped through its field loads, its stores, locals and null tests of objects, and leaves the
  postcondition with `held1`, `held2`, ... the stored fields' `Holds` facts. A stepping call lists
  that each argument object or array of references forms, which the method's entry checks in the
  caller's memory. It does not list where an object's fields lie, what an unsigned scalar field
  loads, or that an object a field holds forms, such as `nodeNextTarget`. The tactic reads those
  from the statement's hypotheses. The call does list the load of the reference field itself, such
  as `nodeNext.facts nodeNextHeld nodeNextTargetLive`. A test of words it names, such as a field
  value against an argument, splits the proof with `by_cases branch1 : ...`.
- A field holding a class outside the model, such as `string`, loads as the reference it holds,
  `Tagged.Tag.of initial item`, never read through. The statement adds `Tagged.Tag.Forms initial
  item`, that the reference forms, and the body may store it into such a field, compare it and test
  it for null, which splits the proof like a test of words. Any reference field may also be set to
  null, through `Owned.store_formed`. A `bool` result leaves
  `case result` for the `Bool` the returned word encodes and `case encoded` for the encoding.
- An array argument of class references, such as `nodes : Node[]`, binds `nodesElement`, the
  element class its allocation records, which covariance may make a class derived from the
  static one, and `nodesLength`. The statement assumes `ReferenceArray.Readable` of each element
  the body loads and `ReferenceArray.Owned` of each it stores, numbered `nodesSlot1`, ..., or
  `ReferenceArray.Live` when it only reads the length. A loaded element is the reference
  `ReferenceArray.of initial nodes index.toNat`, with the premise `ReferenceArray.Forms` that it
  forms, and a stored object adds the premise that it passes the covariance check,
  `storableIn initial nodesElement (.address node) = .ok ()`, which the caller discharges from the
  object's class. The footprint lists `ReferenceArray.entry` of each stored element. Each element
  fact is carried across the stores before it as `ReferenceArray.Holds` or `ReferenceArray.Reads`
  of what the element holds, so a load after a store reads back the stored reference, and field
  facts cross element stores, since no array has fields. An access after a store into another
  array, or into the same array at an index that is not a different literal, is a
  `not outlined:` hole, since the two elements may be one element. A reference outside the model
  used after a call that writes is also a `not outlined:` hole. A `newarr` of class references of a
  literal length, the body's first write, adds the premise
  `CIL.objectFieldSlot * 2 ≤ initial.heapBudget.getD (CIL.objectFieldSlot * 2)` for its slots and a `fresh1Element` def naming its
  element class; its elements start as owned nulls, the array is `fresh1` with `fresh1Identity`
  dating it after every caller allocation, and the footprint forgets its elements through
  `Confined.forget_fresh`. A caller's fields and array elements stay readable across the
  allocation. A reference read from an argument array can be copied to the fresh array
  with its formation and covariance premises. An index into the fresh array that is not
  a literal below its length is a `not outlined:` hole, as is a method with a loop.
- A word array keeps its `ArrayView` and element bindings beside a class instance argument or
  receiver, so indexed element reads and loops use the outline of a standalone word array. Storing
  the array into a class field also requires its `WholeArray` fact and its storage's origin to
  match the array reference. Field-slot writes preserve the array's element contents, so an
  element can be read after the field store. A straight-line element read after a scalar-field
  write or a supported helper call requires separation between the array storage and each written
  field; array validity alone does not establish unchanged contents. Allocation preserves existing
  contents without a separation premise for the fresh storage. Calls that change the array's
  elements need a contract describing those changes and are outside this outline pattern. An index
  expressed in the caller's initial bindings has an entry bound premise. An index depending on
  memory after a write leaves a bound obligation at the read, where the helper and field-store
  postconditions are available.
- Straight-line class methods and supported helpers can use initialized 32- and 64-bit integer
  locals. The outline carries their private storage through scalar field writes and confined
  calls, preserves saved values and expires the homes on return. A helper that writes no caller
  fields preserves caller memory; allocating its local homes does not preserve the entire memory
  state by equality. A test of named words in such a frame splits the proof as it does without
  locals, each side going on from the homes and saved values of the path so far. Frames mixing
  these integers with other local kinds, narrow or native-sized local homes, uninitialized homes,
  escaped local addresses and reference-field or reference-array effects are unsupported. Helper
  summaries allow at most one field store and no nested calls.
- An array argument of structs, vectors or enumerations binds `valuesLength` and is passed as
  `.array ⟨.address values, valuesLength, element⟩`, with the premise
  `WholeArray initial element values valuesLength`. The element is the `elementType` of a field
  that holds such arrays, such as `Tiles.Pairs.elementType`, or a literal such as `.signed32`; a
  struct, vector or enumeration element no field names is a reducible `valuesElement` def. A load
  of a field holding a value array, before any write, binds the array and its length, such as
  `samplesValuesArray` and `samplesValuesLength`, with premises that the field holds it and that
  it is whole. A store into such a field of an argument or loaded array steps through
  `Owned.store_whole`, and each `ldlen`, local, call argument and return of an array is stepped
  with its `WholeArray` fact. A value-array result is an `ArrayView`. A load of the field after a
  write, a store of a null array into it, and a call to a method that takes a value array or loads
  a value-array field are `not outlined:` holes, and an unstepped body over a value array leaves
  its `footprint` to the author. A struct instance method or a method with a loop that takes a
  value array, or a loop that returns one, is refused.
- A call in a body over objects to a method that loads its fields, stores at most one word field of
  an object argument and returns a value it names gets a generated `MethodContract` read from that
  body, with a `Holds` theorem proved by the same stepping and closed at its return by
  `MethodContract.Holds.returns framed post`; `cil_contract_steps` composes the call
  through it, and the callee's store counts as one of the caller's. A callee that loads an object
  from a reference field and stores nothing gets a `pre` asking that some object, such as
  `nodeNextTarget`, is held there with the facts it reads, and a `post` stating the result of
  whichever object the field holds; the caller names that object by its own fact that the field
  holds it, from a store before the call with only calls that store nothing between, or a target
  of its statement. A loop carries the object facts across its iterations, and a `callvirt` in it
  gets a contract like any other call. A loop's statement assumes the same per-object facts, read from its body and callees
  in order; when that reading stops, it assumes a fact of every named field of each object, `Owned`
  where the method or a callee stores the field.
- A call in a straight-line body to a static helper over words gets a contract stub, since what
  the caller should learn of the result is the author's to state: in a body over objects, a helper
  that tests its arguments or throws, and in a body over words alone, one that only computes as
  well. The helper has 32- or 64-bit integer parameters and result and no locals, and its body
  only computes, tests and throws. The stub is a `MethodContract` whose `pre` is `sorry` and whose
  `post` is `final = initial.enterActivation ∧ sorry`, the helper storing nothing, and a `Holds` theorem against
  the helper's method index in `Extracted.program`, split with `by_cases` on each test. When
  `cil_loop_obligation` fails on a throwing side, its error says that the path is reached unless
  one of the definitions it unfolds rules it out. At the call the caller states `permitted1`,
  the helper's `pre` of the values passed in the memory the call runs in, as a hole to prove from
  `assumed`: in a body over words alone, `Memory.empty.enterActivation` for the first call and
  the memory the previous call returned for each later one. `cil_contract_steps` composes the
  call through the contract `with stored1 output1 call1`, naming the memory after it, the result
  and the call's `CallResult`; `kept1` states that memory as the one before the call with the
  helper's activation entered. When a later call uses a helper again, the outline steps to each
  call by its instruction count, `cil_contract_steps n`, and `rename` lines give the same names.
  The proof reads what `post` states of the result as
  `post1` from `call1.post`, which the postcondition hole's comment cites. A wrong `pre` or `post`
  fails in the `Holds` theorem or at the caller; neither error is silent.
- A helper that takes an object or keeps integer locals, tests words it names from its arguments,
  fields and locals, and stores nothing gets the same kind of contract. Its `pre` states the facts
  its body needs before the `sorry`: of an object, such as
  `LiveObject memory gauge ∧ Gauge.Limit.Readable memory gauge`, or `memory.WellFormed` for a
  frame of locals. Its `post` is `final = initial.enterActivation ∧ sorry`, or `sorry` alone when the helper keeps
  locals, whose homes are allocated in the memory. Its `Holds` theorem closes each returning side
  with `MethodContract.Holds.returns`. At the call, `permitted1` gives those facts from the
  caller's own and leaves the rest of `pre` as the hole. The helper's `post` reads fields in the
  memory at the call, which a caller with locals names in `initial` by its field equations, such
  as `gaugeLimitEqual1`.
- A caller that keeps 32- or 64-bit integer locals composes these calls inside its frame: a
  result stored into a local is read back as the word the helper returned, and a test after it
  splits the proof. A body over words alone that keeps such locals beside a helper call, or calls
  a helper that keeps its own, is stated of any well-formed `initial` memory rather than the empty
  one, since the homes are allocated in it; its `Precondition` takes `initial` and its
  `Postcondition` both memories. A helper over words that keeps its own locals and only computes
  gets the contract read from its body, which names its result, instead of a stub.
- A caller without local homes, prior effects or tests can immediately return a helper's word.
  The helper can test its word arguments and store a single word field on one side, or call a
  static method that computes a word from word arguments without locals, branches or calls.
  Both sides must return without local homes. The outline proves the inner contract first
  and states each side's memory effect, including the additional activation for a call.
  A field written on one side needs ownership and belongs to the footprint on both paths.
  Fill the remaining precondition, result and per-side proof holes.
- Other callees leave a `not outlined:` hole naming the callee's method index and the
  `MethodContract` to write and prove with `Holds Extracted.program` at that index.

Where the outline cannot step a path, it leaves a hole whose comment starts with `not outlined:`
and explains what that step needs. When the comment names the instruction, it gives the IL offset,
CIL opcode and operand, for example `IL_0001: stloc.0`. Source lines are included when available.
The `Holes` line counts these paths apart from the obligations. The unedited file elaborates with only
warnings that a declaration uses `sorry`, and `leancil verify` rejects it at the theorem audit for
`sorryAx` until every hole is filled.

Comments give methods, parameters and source files the names the assembly and its PDB hold. A line
break or other invisible character in a name is written as its code, such as `\u000A`, and `-/` and
`/-` as `-\/` and `/\-`, so no name ends its comment. Inside a quoted instruction a line break is `\n`.

A parameter or local whose name is a keyword, no plain Lean identifier or a name the outline uses
for something else is bound under another name. The header gives the name of each such parameter of
the method. Facts about a field are named by the field's offset, such as `accountField8_`, when its
name is no plain identifier or gives a fact the name of another, as the fields `limit` and `Limit`
of one class do. The extraction adds a number to the name of a field that the descriptors of its
class already use, so a field named `rfl` gets the descriptor `Account.rfl1`.

`new-proof` writes this outline for the countdown:

```lean extracted
import Extracted.Loops_Countdown_1347de14
import CIL.Verification
import CIL.StructuralLabels
import CIL.Safety.LoopScaffold

/-! A starting proof of `Countdown`, generated by `leancil new-proof` from its extraction. Each
    `sorry` is a hole: `leancil verify --goals` prints the goal at each, and `leancil verify`
    rejects the file until none remains. A hole commented `not outlined:` marks a path the outline
    could not step. The tactics leave obligations tagged `invariant`, `measure`, `postcondition` and
    `precondition` (at a call), which the holes select with `case`. -/

open CIL.Safety
open CIL (W32 W64)
namespace ExampleProof

set_option linter.unusedVariables false in
/-- Replace with what callers must guarantee about the arguments, or `True`. -/
def Precondition (value : W32) : Prop := sorry

set_option linter.unusedVariables false in
/-- Replace with what `Countdown` guarantees about its result. -/
def Postcondition (value result : W32) : Prop := sorry

bind_entry entry (value : W32) := Extracted.method0
  with [.scalar (.i32 value)] from Memory.empty
  allocating Memory.empty_wellFormed
bind_loop loop := Extracted.method0

/-- The loop's locals at its head: `remaining`. -/
abbrev State (home0 : Reference) :=
  FrameState [] Memory.empty [.word32] W32
    (fun _ => [.bytes .word32 home0]) fun values => [some (.i32 values)]

-- The cutpoint is the loop's back-edge test at Loops.cs:38.
bind_cutpoint header (home0 : Reference) (state : State home0) :=
  Extracted.method0 at loop.latch matching (· matches .brtrue _)
  with entry.frame home0, [.scalar (.i32 state.values)], state.memory

set_option linter.unusedVariables false in
/-- Replace with what holds at every loop head. -/
def invariant (value : W32) {home0 : Reference} (state : State home0) : Prop := sorry

set_option linter.unusedVariables false in
/-- Replace with a quantity each iteration decreases. -/
def measure (value : W32) {home0 : Reference} (state : State home0) : Nat := sorry

theorem correctness (value : W32) : Ensures Extracted.program 0
    (fun args initial => args = [.scalar (.i32 value)] ∧ initial = Memory.empty ∧
      Precondition value)
    (fun _ _ _ results => ∃ result : W32, results = [.scalar (.i32 result)] ∧
      Postcondition value result) := by
  rintro args initial ⟨rfl, rfl, assumed⟩
  obtain ⟨home0, entered, enter⟩ := entry.checked value
  have setup := enter.setup
  have entryFrame := enter.frame
  refine invoke_loop_satisfies Extracted.program_method0 rfl setup (header home0) (invariant value)
      (measure value) (fun start => ?_) ?_
  · have entryFrame := entryFrame []
    cil_loop_recurse start value
    case invariant => sorry -- invariant at the first loop head
  rintro ⟨remaining, current, frame⟩ holds recurse
  -- `holds` is the invariant at this loop head and `assumed` the Precondition; each side below
  -- names the test it took, such as `guard`.
  by_cases guard : remaining = 0#32
  · -- leaves the loop at Loops.cs:40
    cil_loop_finish [guard]
    case postcondition =>
      refine ⟨_, rfl, ?_⟩
      sorry -- Postcondition at the return at Loops.cs:40
  · -- another iteration
    cil_loop_recurse recurse (remaining - 1) [guard]
    case invariant => sorry -- invariant again at the loop head
    case measure => sorry -- measure decreases over this iteration

#print axioms correctness
end ExampleProof
```

It verifies once the precondition is `True`, the postcondition `result = 0`, the invariant `True`,
the measure `state.values.toNat`, and each tagged case is proved, the measure case by showing that
`remaining - 1` is smaller than a nonzero `remaining`.

A shape the outline cannot state is refused at the `proof outline` stage, exiting with `1` and
writing nothing; the message names the parameter, local, loop or test and what it lacks.

## Verify

```text
leancil verify output-directory [--proof proof.lean] [--theorem name] [--proof-root package]
    [--fresh] [--rebuild-library] [--goals] [--trace] [--dependencies] [--format text|json]
    [--force-full-verify] [--full-artifact Lib=directory]...
```

`verify` establishes one named theorem about an extraction. In order, it:

1. checks the extraction artifacts as `check` does;
2. opens the certified framework library from its cache, or builds it on a cache miss (see
   [stage progress](#stage-progress));
3. checks the selected proof with Lean and kernel-replays it;
4. audits the theorem's transitive axioms, permitting only `propext`, `Quot.sound` and
   `Classical.choice`;
5. checks artifact and source identity again and writes `verified.json` in the output directory.

Its guarantee is exactly the theorem's statement, including its preconditions and quantifiers.
Standard output carries only the report; standard error carries stage progress and diagnostics.
Lean and Lake must be installed.

| Option | Meaning |
| --- | --- |
| `--proof` | The proof file. The default is the saved setting, else `Proof.lean` in the output directory. |
| `--theorem` | The theorem to check. The default is the saved setting, else `ExampleProof.correctness`. |
| `--proof-root` | The Lake package holding the proof's own modules; see [consumer proof packages](CONSUMERS.md#consumer-proof-packages). |
| `--deep-checks digests.sha256` | Joint image binding checks using consumer-stated digests; see [deep verification](#deep-verification). |
| `--fresh` | Bypass proof and support reuse; the source-bound library cache is kept. |
| `--rebuild-library` | Rebuild the library as well. CI bypasses the local library cache automatically. |
| `--goals` | Print the goal at each hole; see [goals of an unfinished proof](#goals-of-an-unfinished-proof). |
| `--trace` | Log each step the proof takes; see [trace the proof's steps](#trace-the-proofs-steps). |
| `--dependencies` | Print the [proof dependencies](#proof-dependencies) in text or include the full input map in JSON. |
| `--format json` | Print one JSON report; see [machine-readable verify output](#machine-readable-verify-output). |
| `--force-full-verify`, `--full-artifact` | Re-check imported libraries; see [verify with imported contracts](#verify-with-imported-contracts). `--full-artifact` requires `--force-full-verify`. |

The tool ships the framework's `CIL` sources only. A proof imports `Extracted` (or a method's
`Extracted.KEY`, see [Editor workspace](#editor-workspace)) and `CIL.*`;
`CIL.Safety.Memory.empty` is the caller memory with no allocations. LeanCIL's own example and
test modules are not shipped, and a proof importing one is rejected as `invalid-request`.

### Stage progress

Each Lean or Lake process `verify` and `workspace` start is a stage, and stderr reports it:

- On a terminal, a stage prints a `START` line, a `PROGRESS` line every 10 seconds, and an `END`
  line with the exit code and duration.
- When stderr is a file or a pipe, a stage shorter than 20 seconds prints nothing, so a warm run
  leaves stderr empty. A longer stage prints a `PROGRESS` line every 20 seconds and then its `END`
  line.
- The removal of unused cache directories after a run publishes a library entry is a stage of
  its own: when it chooses any directory, fails or reaches its time limit it prints its `START`
  and `END` lines, even when stderr is a file, and never `PROGRESS` lines, see
  [Library cache](#library-cache).

A `PROGRESS` line of a Lake build carries Lake's job count:

```text
PROGRESS Building fresh Lean verification library: 212 of 332 Lake jobs (240s)
END Building fresh Lean verification library (exit 0, 501.7s)
```

### Library cache

The certified library is the compiled framework. It holds every `CIL` module and every module of
`StrictBinding`, the library that `--deep-checks` states its theorems with, and each module is
kernel-replayed. The library
certifies every proof and proof dependency for one framework version, and building it takes
several minutes. It is cached in the directory `LEANCIL_CACHE_DIR` names, by default
`<local application data>/LeanCIL/libraries`, under a key of the framework sources, toolchain
and platform. A cache miss first prints one line saying what is being built and kernel-replayed
and where later runs reuse it from. A run that uses a library it did not build, whether supplied,
cached, or downloaded and kernel-replayed into the cache, checks the library's files against its
manifest and traces the stage `Opening certified Lean verification library`; a run under
`--force-full-verify` opens a cached entry the same way.

A run builds a library in the temporary directory and publishes it as a cache entry. It renames the
directory where the two lie on one volume and no process holds a file of it open, and copies the
files otherwise. Before it reads the entry it hashes every published file against the manifest. On
Windows a renamed entry keeps the access rules it inherited from the temporary directory.

An entry of a whole library holds about 1.2 GB; a closure entry holds only its modules. Every
`verify`, `workspace` and `watch` process that reads an entry in place records its use in the
entry directory's write time and holds a lock on a file beside the entry (`<key>.use`) until it
ends; the lock files are never deleted. A process that cannot create the lock file for want of
permission runs without it. `LEANCIL_CACHE_DIR` should name an absolute directory that only
LeanCIL uses. On Windows Lake cannot read a file whose full path is longer than 259 characters,
so a run refuses a library, cached or supplied, that holds a compiled module file beyond that
length and names the file; for a whole library this limits the cache directory's path to about
120 characters.

A run that publishes an entry removes cache directories that it judges unused, once, before it
continues; there is no setting that turns this off. When the pass chooses any directory, fails or
reaches its time limit it prints a stage to stderr, even when stderr is a file: `START Removing
up to <n> unused certified library cache directories` with the number chosen, or a `START` line
without a number when it chose none, and an `END` line with the number removed and the duration.
The number removed is smaller when a process holds an entry the pass chose, when an entry was
used or became a link after it was chosen, and when an entry could not be renamed or deleted.
The pass reads each package's lakefile for at most two seconds and stops choosing, reading and
removing after a minute, so a project on a mount that does not answer can delay it by up to a
minute; a deletion already under way can finish later. Whatever it could not read in that time it
keeps, whatever the age of its pin, past the limit it removes no entry and no pin, and the `END`
line says that it stopped at the limit or how many lakefiles it did not read in time. Nothing
the pass raises fails the run: a failure is reported on the `END` line, with exit 1. Nothing
else is printed. Removal goes by age and recency of use, not by whether anything needs the
library later:

- An entry not used for `LEANCIL_LIBRARY_RETENTION_DAYS` days (default 7) is removed. A value
  below one day counts as one day, so nothing used within the last day is removed.
- When more than `LEANCIL_LIBRARY_MAX_ENTRIES` entries exist (default 8), counting closure
  entries, the least recently used ones beyond that number are removed, except those used within
  the last day.
- Staging directories, download archives and unfinished pin files left by killed runs that are
  over a day old are removed.
- The entry the run uses, an entry whose lock another process holds, and an entry that a
  `workspace` package still requires by path are kept, whatever their age. The package records
  that in a `<key>.pin-*` file beside the entry, which every `workspace` run renews. A pin
  renewed within a day always counts. Otherwise a package whose lakefile can be read keeps the
  entry for as long as the lakefile names a directory ending in the entry's key, whatever the age
  of the pin and however the cache directory is spelled; the pin stops protecting the entry when
  the lakefile names another key or none. When a read of the lakefile finishes and finds the
  package missing or unreadable, as when a drive is unmounted or the project was moved, the pin
  protects the entry until it has not been renewed for the retention period, and a pin that
  cannot be read is treated the same way. A lakefile that is not read in time keeps the entry
  for that pass, and a pin that a pass set aside and did not finish with is put back and judged
  again.
- A directory is removed only if its name is exactly a library key and it holds the manifest and
  receipt that a publisher writes, or its name is a library staging name. The `success-v1`
  directory, `.lock` and `.use` files and every other name are left alone, and so are links.
- The pins and closure records of a removed entry are removed with it.

Each setting is a positive number, a whole number for the entry limit; any other value keeps the
default. Infinity and values too large to count mean for ever, or as many entries as can be
counted.

An entry removed while its owner was away is rebuilt, or downloaded for a release, by the next
`verify`, which prints the stage lines of that build. A package that `workspace` wrote keeps its
entry while its lakefile can be read and names the entry. A package that is found missing or
unreadable for longer than the retention period without a `workspace` run, or whose lakefile
names another library or none, loses the entry, and `leancil workspace` sets it up again.

With no whole library cached, `verify` of one proof without `--proof-root` first builds a closure
entry: the framework modules that the proof, the extraction, its symbols and the statement display
import, transitively, together with those of the audit executable.

- Every module of the entry is kernel-replayed. Its cache key and receipt name exactly that
  module list, and `verified.json` records that key as `libraryKey`, `closure` or
  `closure-cache` as `libraryBuild` and the list as `libraryModules`.
- The entry holds no other framework source, so a module outside it can be neither imported from
  it nor built into it. `verify` reads the import headers of the compiled proof and extraction
  and refuses a framework import the entry does not hold.
- After a verified result is reported, the same command builds, replays and caches the whole
  library, which stderr announces, reusing the entry's compiled modules where Lake's traces
  allow, and removes the entry once no process reads it. If that build fails, the verified
  result and its `verified.json` stand, and the command reports the failure and exits nonzero.
- A failed proof, or one with open goals under `--goals`, leaves the entry for the next run.
- One closure entry exists per library: a proof with other imports builds the whole library.
- `--proof-root`, batch, contract-import and `--force-full-verify` verification, `workspace`,
  `watch`, CI and `--rebuild-library` use the whole library only, and a package never requires a
  closure entry by path.

Verification sessions read a cache entry in place, as do packages that require it by path after
`workspace`, and Lake rebuilds a required module it finds out of date inside the entry. Each run
therefore hashes every file of the entry against the manifest its receipt binds, about half a
second for the whole library.

- An entry that does not match is named on stderr and replaced by a rebuilt library. On Windows
  the replacement fails while another process, such as an editor, holds the entry's files open.
- `verify` also compares the library's files, by name, length and write time, with those it had
  when it was opened, each time it snapshots the library's compiled modules after a build and
  once more before single-file and batch verification write their reports; a difference fails
  the run.
- A command that finds another building or opening the library waits for it and says so on
  stderr.

To use a prepared library instead of the cache, set `LEANCIL_CERTIFIED_LIBRARY` to its directory
and `LEANCIL_CERTIFIED_LIBRARY_SHA256` to the independently trusted SHA-256 of its
`cache-manifest.json`. The library must have the tool's library key and sources; a missing digest
or any mismatch fails the run. It is hashed against its manifest before a package requires it by
path, and `--rebuild-library` does not bypass it.

A release package can include certified-library descriptors for each supported runtime
(`linux-x64`, `win-x64`, `osx-arm64`), or a consumer pinning a `main` commit can point
`LEANCIL_CERTIFIED_LIBRARY_DESCRIPTOR` at a pinned `certified-library-release.<runtime>.json`
file or at a directory containing those files (one per runtime). On the first cache miss, the tool
downloads that exact release asset from the official LeanCIL GitHub repository. The descriptor pins
its archive hash, producer manifest hash, runtime and source/toolchain key. Schema 2 also pins
the [release workflow and run](CI.md#maintenance-and-releases), source commit, framework
source key and Lean version. The tool accepts schema 2 downloads from a push to `main` or a
matching `v*` tag in the official workflow. Manual dispatches on any branch, including `main`,
can pack test bundles. The tool rejects their schema 2 descriptors and those from forks.
A different CLI revision can reuse the library when its framework inputs match. A schema 1
descriptor still requires the same archive, manifest, runtime and library identity checks.

The tool validates and independently kernel-replays the download before issuing a local cache
receipt. For a missing descriptor, an incompatible library or an unavailable download, the tool
builds from the packaged sources. `--rebuild-library` bypasses the download and local cache.

To obtain or refresh pinned descriptors when bumping a LeanCIL commit pin (no Lean installation
required), run `--release-tag` from the pinned LeanCIL checkout to get the platform-independent
release tag, then download the descriptors for that release:

```sh
dotnet run --file scripts/PackageCertifiedLibrary.cs -- --release-tag
gh release download "$RELEASE_TAG" --repo NethermindEth/LeanCIL \
  --pattern 'certified-library-release.*.json' --dir path/to/pinned-descriptors --clobber
```

Before pinning a descriptor, verify its digest against a separately trusted value or compare it
byte for byte with the copy under `verification` in a tool package whose digest you trust.

Set `LEANCIL_CERTIFIED_LIBRARY_DESCRIPTOR=path/to/pinned-descriptors` so Linux CI, Windows and
macOS runs each pick their own runtime's descriptor automatically, or install the `.nupkg` tool
package attached to that same release (which already embeds all runtime descriptors). Whoever packs
a release produces the descriptors and archives as
[release assets](performance/LibraryDistribution.md#release-assets) describes.

### Saved settings

The first invocation saves the proof and theorem selection in `verification.json` in the output
directory, apart from the success report:

```json
{
  "schema": 1,
  "proof": "../../Examples/Proofs/Add.lean",
  "theorem": "ExampleProof.correctness"
}
```

Proof paths in settings are relative to the artifact directory; command-line paths are relative to
the current directory. With `--proof-root`, the settings also record the package root as
`proofRoot`. The settings are kept after a failed proof and after re-extraction, and can be
versioned separately from reports. Explicit `--proof`, `--theorem` and `--proof-root` arguments
override the saved values.

Run verification using the saved settings:

```sh
leancil verify artifacts/Add
```

Every invocation validates the request's identity and required proof evidence. Authenticated
caches can reuse unchanged certified builds and an unchanged proof's result (see
[local support cache](CONSUMERS.md#local-support-cache)); source and hash checks, audits and
required kernel replay apply regardless. `--fresh`, `--rebuild-library`, `--force-full-verify` and
`LEANCIL_DISABLE_SUCCESS_CACHE=true` each bypass the reuse of support builds and proof results;
only `--rebuild-library` and CI also bypass the certified [library cache](#library-cache). A failed
proof removes the previous `verified.json`.

When the assembly or the extractor changed since extraction, `verify` first extracts again from
the settings `identity.json` records (assembly path, method, profile, assumptions, references and
imports) and prints `Re-extracted artifacts/Add: the assembly changed since extraction.` (on
stderr with `--format json`); a method that no longer exists then fails at extraction. An
artifact that changed while its assembly and extractor did not is rejected as tampered.
`verify-batch` does not extract again; it reports such an output as a stale input.

### Reading the report

A successful run prints, among the assumptions and paths:

```text
Verified: ExampleProof.addTwo_holds
  Assembly: Examples, Version=1.0.0.0, Culture=neutral, PublicKeyToken=null
  Subject: System.UInt32 Examples.Loops::AddTwo(System.UInt32) (method 1) via CIL.Safety.MethodContract.Holds
  Extraction entry: System.UInt32 Examples.Loops::TallyTwice(System.UInt32)
  ...
  Statement:
    ExampleProof.addTwo_holds : ExampleProof.addTwoContract.Holds Extracted.program ExampleProof.addTwo
  Lean messages (1):
    TallyTwice.lean:38:0: info: 'ExampleProof.addTwo_holds' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- `Subject:` names each method the statement's conclusion is about, and `Premise:` each method a
  hypothesis names. A method counts when a framework predicate with `program : CIL.Program` and
  `method : Nat` parameters (`CIL.Safety.invoke`, `MethodContract.Holds`, `LoopTerminates`, ...) is
  applied to `Extracted.program` and an index that reduces to a literal. An index the statement
  quantifies over is reported as not fixed, and predicates the proof defines are not looked into,
  so a line never names more than the statement does. `Extraction entry:` is the method the
  extraction started from; it says nothing about which method the theorem concerns.
- `Statement:` is printed in Lean notation from the audited proof module. Only the notation of
  the modules the proof imports applies, including consumer modules under `--proof-root`; the
  proof's own declarations are loaded without their extensions, so notation a proof defines cannot
  change the text. `verified.json` keeps the auditor's text in `theoremAudit`, which is printed
  instead, with `Subject: not identified`, if Lean cannot print the statement.
- `Specification:` follows the statement when it names definitions of the proof file, such as a
  `Precondition` and `Postcondition`: each is printed as `def name binders : type := body` from
  its elaborated value, in the statement's notation, before the definitions its own body names.
  `verified.json` records the same list as `specification`, each entry with its `name` and `text`,
  so changing a definition changes the report and the certificate. A definition that matches on
  its arguments or recurses is printed as Lean elaborates it, in terms of the auxiliary
  definitions it compiles to, and the field accessors of a structure the proof declares are not
  listed. Definitions of modules the proof imports are named in the statement and not printed.
- `verified.json` is the certificate, schema 9. Its `binding` section has the run's `mode`, the
  `digests` file, statement `sources` and `images` the run read, and, as `facts`, every fact about
  the assembly image that verification trusts, each with its `id`, `status`, `theorem` and
  `reason`, in this order: `body-bytes`, `metadata-rows`, `member-links`, `platform-type-kinds`,
  `enum-underlying-types`, `value-tuple-field-order`, `object-fields`, `layout-content`,
  `dispatch-catalogs`, `static-data`, `generic-constraints`, `public-key-tokens`,
  `import-identities` and `imported-layouts`. `verify` writes `mode` `default`, reads no digest
  file, sources or image, and lists every fact as `trusted`, with no theorem or reason.
  `verify` accepts no certificate of another schema, mode or fact list, nor one with a missing,
  repeated or reordered fact or an unknown status: a cached result whose certificate it refuses
  is verified again.
- `Lean messages` lists the informational and warning messages of the proof file, such as
  `#check`, `#eval` and `#print axioms` output, at `file:line:column` in the proof. The first 60
  lines are shown; `proof-messages.txt` in the artifact directory holds the full text, and the
  report names it when lines are omitted. Messages are stored with the cached proof, so a run that
  reuses the proof shows them too. They are also printed on failure, after the diagnostic, so
  query commands work while a proof is unfinished, including under `--proof-root` when proof
  checking itself fails.

### Proof dependencies

Use `leancil verify artifacts/Add --dependencies` to see the audited statement, its inputs
and any assumptions. To inspect the same information in a tool, use `--format json`.
Every successful verification report includes `proofGraph`. A failed proof or a compile-only
check has no graph. In a batch, each graph belongs to its request, even if another request
writes the final certificate in the same directory.

The graph has `schema` 1, a `root` node ID, `nodes` and directed `edges`. Each edge has
`from`, `relation` and `to`. Resolve IDs within that graph. Each node has an `id`, a
`kind`, its `evidence` and the corresponding `detail` from the verification.

- Start at `theorem`. Its `detail.name` and `detail.statement` identify the exact theorem
  as the auditor printed it. A `checked-with` edge identifies the extraction used in the
  proof. An arbitrary theorem can ignore that extraction. Read the statement to see what
  the theorem establishes about the method.
- Follow `depends-on` to the theorem's audited axioms. A `references` edge identifies a
  [shared theorem](CONSUMERS.md#local-support-cache) and the hashes of its compiled module.
  These direct references cover extraction-independent consumer support. The graph omits
  intermediate proof steps and indirect theorem references.
- Definitions marked `display` give the specification when available. Batch verification
  omits the separate pretty-printing pass. A displayed definition alone establishes no
  contract match. A gate can also supply an audited claim,
  a contract pin, a comparison result or a separate witness of one permitted execution.
- An `assumes` edge identifies a premise of the original proof. A published contract
  carries its slot, implementation and interface digests, source of assurance and deployment
  obligation. Only a separately checked composition theorem can add a `discharges` edge
  for an independently verified import. Local gate matching does not replace that theorem.
- Check the profile, initialization assumptions, external effects and binding coverage.
  The `trusted-binding` node lists all binding facts the verifier takes as premises.
  Benchmarks and runtime comparisons supply no kernel evidence and cannot discharge
  an assumption in this graph.
- Follow `recheck-on-change` to the assembly and extraction digests, framework key and
  proof inputs. The extraction digest covers the profile and import pins. A change to
  any of these inputs requires verification against the new inputs.

Use `--dependencies --format json` with `verify` or `verify-batch` to include each request's
full input map in the `inputs` node under `detail.inputs`. Compare those maps to identify
changed files and settings. The keys can contain absolute paths. The shorter reports
include `proofSha256` and `inputsSha256`. The latter hashes the UTF-8 bytes of the map
in ordinal key order, serialized with the default `System.Text.Json` options.

The verifier constructs the graph from the checked result and its matching extraction
identity, including on an authenticated cache hit. A saved report is a record of that run.
Run `verify` to establish the result against the current files.

### Goals of an unfinished proof

`leancil verify ... --goals` prints the goal at each `sorry` written in the proof, the goal before
each tactic that raised an error and each goal a tactic block left unsolved, once each and in
source order. For the countdown outline of [start a proof](#start-a-proof):

```sh run fails
leancil verify artifacts/Countdown --proof Proofs/Countdown.lean --goals
```

Its diagnostic on standard error starts with:

```text stderr
Invalid: 8 goals remain in Proofs/Countdown.lean.
  Stage: open goals
  Next: Prove each goal listed below in place of its `sorry` or failing tactic, then rerun.
  Goals (8):
    Proofs/Countdown.lean:17:41: sorry
      value : W32
      ⊢ Prop
    Proofs/Countdown.lean:20:49: sorry
      value result : W32
      ⊢ Prop
```

Each entry is the place in the proof, then `sorry`, `failing tactic` or `unsolved`, then the
goal as Lean prints it there: its case tag, hypotheses and target, in the names the proof file
opens. A `sorry` written as a term, such as the body of a definition, is listed with the type it
stands for.

When any goal is open, the run exits with `1` at the `open goals` stage, with kind `unsolved-goal`
in [`failed.json`](#failure-reports), unless Lean reported an error, which fails at
`proof checking` as without the option. A verification without `--proof-root` stops right after
the proof check, skipping kernel replay and the audit, which could only refuse such a proof. Under
`--proof-root` the package's replay and audit run before the goals are read. With no goal open,
verification continues as it does without `--goals`. A `sorry` anywhere in the proof file is an
open goal, whichever theorem is selected. The proof's other messages are not listed with the
goals: the report gives their count and `proof-messages.txt`, which holds them. A failed
verification without `--goals` names the option on a `Goals:` line after `Next:`.

`--goals` checks the proof with `import CIL.Observe` added as for `--format json` and the Lean
option `cil.goals` set (see [PROOFS-STEPPING](PROOFS-STEPPING.md#observer-linter)), and
its result is cached apart from one without it. With `--format json` the goals are the report's
`goals`. [`leancil watch --goals`](CONSUMERS.md#watch) prints them after every save.

### Inspect saved goals

Save the JSON from a single verification with `--goals`. An unfinished proof exits with code
1 and still writes its report to standard output. Once the run has captured its proof inputs,
the report includes a `revision`. You can inspect that file as often as needed without running
Lean, opening the package or reading paths named by the report.

```sh
leancil verify artifacts/Countdown --proof Proofs/Countdown.lean --goals --format json > goals.json
leancil obligations goals.json
leancil obligations goals.json --id "$goal_id" --format json
leancil obligations goals.json --compare earlier.json
```

`obligations` always emits JSON. A successful inspection means the query succeeded. It issues
no certificate. A saved report can be edited, so use the ordinary verification and replay
process for any assurance decision.

In schema 1, `obligations` lists the open goals. Each has a proof location, a kind, a goal
and an `id`. A single `verify --goals --format json` report with a revision and method includes
the same `id`, `diagnostics` and `nextAction` on each element of `goals`. Pass the ID directly
to `obligations --id`. Repeated goals at one position have separate IDs.
An ID belongs to the selected method, theorem and input fingerprints. Reordering JSON fields
keeps the same IDs. A changed revision or an unknown ID fails the lookup. Save a new report
after editing a proof to see new goals.

For a recognized execution goal on the extracted program, `method.index` and `cil.pc` locate
the step. `cil.ilOffset` and `cil.instruction` identify the original instruction.
`cil.leanInstruction` is the observation from Lean. `cil.source` uses matching PDB information
for navigation. `unknown` explains missing fields, for example when the goal is a proposition
with no CIL position. The report handles the two indexes independently. A method index
above 2,147,483,647 leaves `method` null, and a pc above that limit leaves `cil` null.
A smaller pc past the end of the method keeps its `cil.pc` but has no IL offset,
instruction or source location from the manifest.

Each goal's `diagnostics` lists zero-based indexes into `failures` for `verify` and into
`diagnostics` for `obligations`. They select every diagnostic at the same proof file, line
and column. A diagnostic without a usable location stays in the list without a link.
Locations use a nonempty file name, a line starting at one and a column starting at zero.
One tactic can leave several goals. Inspection recomputes the ID and links from the saved
observations and gives the following advice in `nextAction`. Treat unfamiliar values as
`review-diagnostics`.

| Value | Suggested action |
| --- | --- |
| `fill-hole` | Replace the `sorry` using the displayed goal. No diagnostic matches this location. |
| `inspect-goal` | Read the goal and hypotheses. No diagnostic matches this location. |
| `inspect-missing-fact` | Inspect the linked diagnostic's `missing.shape`, `missing.residual`, `state` and `suggestions`. |
| `review-resource-limit` | Check the resource named in the diagnostic. |
| `review-unsupported` | Review the unsupported extraction before attempting a proof. |
| `review-diagnostics` | Read the diagnostic, or all matching diagnostics when the location is ambiguous. |

The `observation` is `unproved`, `unsupported`, `refutation-reported`, `inconclusive` or
`no-open-goals`. `goalsObserved` distinguishes an empty list of observed goals from an
unavailable observation. A timeout alone supplies no counterexample.

`--compare` requires the same entry method and theorem. Each field in `changes` is `same`,
`changed` or `unknown`. `fingerprints` separates the assembly, generated extraction, extractor,
profile, proof file, dependencies and specification. Dependencies cover the library sources,
recorded assembly and contract inputs, and the rest of the consumer package snapshot, so even
an unrelated change in that snapshot can invalidate an ID. The specification compares the
printed statement and its observed definitions. If either run lacks the statement, the
specification change is unknown.

`goalComparison` compares both full reports, even when `--id` limits `obligations` to one
current goal. When both runs recorded a `goals` array, `matched` lists pairs of `earlierId`
and `currentId` in current report order. `earlierOnly` and `currentOnly` list unpaired IDs
in their own report order. Use each ID with the report that produced it. A goal seen only in
the earlier run may simply have gone unreached in the current run.

Two observations match when their kind, printed goal (with line endings normalized), proof
file, line and column agree. The recorded `method` and `cil` details must also agree, including
any C# source location. Inspection compares file names as recorded and ignores JSON field
order. It pairs repeated observations in order, using each at most once.

`earlierObserved` and `currentObserved` indicate which runs recorded goals. An empty array
counts as an observation. If either array is missing or null, all three comparison lists are
null. Without `--compare`, `goalComparison` is null.

For a local MCP client, configure `leancil` as the command with arguments
`obligations goals.json --mcp`. You may include `--compare earlier.json` before `--mcp`.
The server uses MCP 2025-11-25 over standard input and output. To list goals, send
`{"name":"list_obligations","arguments":{}}` as the parameters of `tools/call`. To look up
one goal, use `{"name":"inspect_obligation","arguments":{"id":"..."}}` with its full ID.
Both tools return the CLI result in `structuredContent` and as JSON text.
Each call rereads only the files selected at startup,
so replacing a file with a new report invalidates old IDs. The client cannot select paths,
edit proofs or start verification. Each report is limited to 32 MiB and each request to
16 KiB. Closing standard input ends the session.

## Diagnostics

Method and call validation failures name the rejected item and the method containing it. A
rejected call reports its callee, caller, IL offset and declaring assembly scope. For example, a
reachable `System.Environment.ProcessorCount` call is outside the admitted runtime models. Exact closed
`typeof` comparisons are supported; a `GetTypeFromHandle` call outside those patterns is
unsupported. The diagnostic identifies metadata/CIL validation as the failing stage and links to
the supported subset.

When proof checking fails, the report leads with `Lean errors (N):`: each
`error:` diagnostic with its `file:line:col`, the module Lake was building and
its full message block, omitting axiom reports, traces and warnings. Each error
is printed once. A message longer than 40 lines or 400 columns, and every error
after the first 20, is shortened or left out of this summary and printed in full
under `Details:`; nothing else follows. When the output holds no Lean error,
such as a crashed tool, `Details:` holds the whole output instead. The
unmodified output is the `message` of [`failed.json`](#failure-reports) and,
when `LEANCIL_TRACE_DIRECTORY` is set, its transcripts.

Lean prints an internal error when its runtime or a tactic reads a part of a term or an array
that is absent, and elaboration then continues on a default value. The messages are
`PANIC at ...`, `INTERNAL PANIC: ...`, `Error: index out of bounds`,
`Stack overflow detected. Aborting.` and `LEAN ASSERTION VIOLATION`. One counts where a line of
the output of Lean, Lake or the audit executable, or a line of a message Lean logged, starts with
that exact text, which is how Lean's runtime writes it. The same words inside a sentence, a goal or a term are ordinary output,
and a failed tactic, an expected rejection and the goals of `--goals` are Lean errors with their
own kinds. Every command that runs
Lean, Lake or the audit executable fails when their output holds one, including when the
process exits with `0`, so `verify`, `verify-batch`, `gates`, `check`, `audit-library`,
`workspace` and the certified library build write no report or certificate from that run. The
report starts with `Lean or a LeanCIL tactic reported an internal error.` and leads with
`Internal errors (N):`. It lists each message once with the number of times it was printed, its
`file:line:col` when Lean logged it at a position, and the module Lake was building. The Lean
errors of the run follow. In a batch, an internal error printed while building one request's
proof module fails that request, whether or not the build as a whole succeeded, and one printed while building a module the requests share
fails each of them. The [failure report](#failure-reports) has kind `internal-error`.

On Windows under load, desktop heap exhaustion or a pending restart can cause a child process
(`git`, `lake`, `lean` or `leancil-audit`) to exit before initialization with `0xC0000142`
(`STATUS_DLL_INIT_FAILED`, signed `-1073741502`, or `error: Lean exited with code 3221225794` from
Lake). LeanCIL retries these exits up to twice with short backoff (removing any partial `git clone`
target directory before retrying). If the failure persists, the run fails without counting a
`rejected` gate as rejected, reports kind `process-init-failed`, and surfaces `, kind:
process-init-failed` in `verify-batch`, `gates`, and `gates --require-results` summaries.

Verification checks a copy of the proof, `Extracted.lean`, the PDB names and, under
`--proof-root`, the package's sources and its proof module. A location in a copy cites the file it
was copied from, at the same line and column, and Lake's module names the proof's own module, so
editors and terminals open the file the developer edits. Only a copy byte-identical to its
original when it was made is mapped; a generated module keeps the path Lean printed. Direct
verification checks the proof with `lean --json` and renders each message in Lean's
`file:line:col: severity:` form. Informational messages, which plain Lean output prints without a
position, appear there as `info:` entries, and the proof's own messages follow under
[`Lean messages`](#reading-the-report).

## Failure reports

A failed `verify` writes `failed.json` next to where `verified.json` would go and
removes any `verified.json`; a later successful verification removes
`failed.json`. `verify-batch` writes the same report into each failing request's
output (for the last request of an output, as with `verified.json`) and as the
`failure` field of each `--results` entry (`null` when there is none).

```json
{
  "schema": 1,
  "kind": "unsolved-goal",
  "resource": null,
  "stage": "proof checking",
  "theorem": "ExampleProof.correctness",
  "module": "Proofs.Mix",
  "proof": "/work/package/Proofs/Mix.lean",
  "output": "/work/artifacts/Mix",
  "method": { "entry": "System.UInt64 Calls::Mix(System.UInt64,System.UInt64)", "assembly": "Contracts, Version=1.0.0.0, ...", "assemblySha256": "..." },
  "file": "/work/package/Proofs/Mix.lean",
  "line": 12,
  "column": 3,
  "diagnostics": [
    { "kind": "unsolved-goal", "resource": null, "module": "Proofs.Mix", "file": "/work/package/Proofs/Mix.lean", "line": 12, "column": 3, "message": "unsolved goals\n..." }
  ],
  "message": "Command failed (1): lake build ...",
  "rerun": ["leancil", "verify", "/work/artifacts/Mix", "--proof", "/work/package/Proofs/Mix.lean", "--theorem", "ExampleProof.correctness", "--proof-root", "/work/package"]
}
```

`kind` is one of:

| Kind | Meaning |
|------|---------|
| `unsupported-extraction` | `check` rejected the method in metadata and CIL validation, or Lean rejected the extraction certificate |
| `stale-input` | The assembly, extraction artifacts or proof inputs changed after extraction or during verification |
| `internal-error` | Lean, Lake or the audit executable printed an [internal error](#diagnostics), such as a panic in a tactic. The run is rejected whatever its exit code, and the report says nothing about whether the proof holds |
| `process-init-failed` | A child process exited on Windows with `0xC0000142` (`STATUS_DLL_INIT_FAILED`, `-1073741502` or Lake's `Lean exited with code 3221225794`) after bounded retries; an environment or resource-pressure failure rather than a proof failure |
| `elaboration-error` | A Lean error other than an unsolved goal or a resource limit |
| `unsolved-goal` | A Lean `unsolved goals` error, or a `verify --goals` run that stopped at the goals it found open |
| `resource-limit` | Heartbeats (`(deterministic) timeout`, `(kernel) deterministic timeout`) or recursion depth; `resource` names which |
| `replay-or-audit-rejected` | Kernel replay or the theorem and axiom audit rejected the proof |
| `refutation` | The theorem verified and states a contract's counterexample, `MethodContract.Refuted`, `OutcomeContract.Refuted` or `OutcomeContract.RefutedCLR` |
| `invalid-request` | The proof or theorem selection is invalid |
| `unclassified` | Anything else, such as a missing tool; read `message` |

The request's `kind`, `file`, `line` and `column` are those of the first diagnostic. `diagnostics`
lists each distinct internal error and then every Lean error of the request's own modules with its
message block, so an internal error gives the request its kind. Lines are 1-based and
columns 0-based, as Lean prints them. Locations in the session's copies cite their originals, as
in the text report. `message` is the original output, unmodified; `rerun` reruns just that
request. Classification uses only the stage, LeanCIL's own messages and Lean's error prefixes
above. Only a verified theorem whose elaborated statement is a contract's `Refuted` is a
refutation, as reported by the theorem audit; an unsolved goal is never a refutation. The audit
rejects a requested theorem that states `Not` applied to a contract's `Holds`, as kind
`replay-or-audit-rejected`: a run the model does not cover, such as an `unsupported` fault, proves
such a negation without any fault of the method. A lemma the requested theorem uses may state it. A
refutation names `Extracted.program`, directly or through definitions whose value is that constant,
and one of the extraction's methods, callees included; `verify` refuses any other subject at stage
`theorem audit`. A verified refutation keeps its `verified.json`, the certificate of the
refutation, whose `refutation` records the contract, the refuted method's signature with the
identity and SHA-256 of the assembly defining it, and the theorem's position. It also writes
`failed.json` with kind `refutation`, located at the theorem's name, whose `method` is that
method and assembly.

### Machine-readable verify output

`leancil verify ... --format json` prints one JSON report on stdout instead of the text report,
and nothing on stderr except [stage progress](#stage-progress); the exit code is the same as
without it. `--format text` is the default. The report has `schema` 2, `result` (`verified` or
`failed`), the `stage` that failed, the `theorem`, `method`, `proof` and `output`, and on success
the `axioms`, the `statement` and its `specification`, the definitions
[`Specification:`](#reading-the-report) prints, each with its `name` and `text`, and the
certificate's [`binding`](#reading-the-report) section; a run that issued no certificate has
`binding` `null` and says so in `unknown.binding`. The proof's own
Lean messages are in `messages`, and `rerun` repeats the run. With `--goals`, `goals` lists each
open goal with its `file`, `line`, `column`, `kind` (`sorry`, `failing tactic` or `unsolved`),
`goal` and any observed [method and CIL position](#inspect-saved-goals). With the method and
revision available, each goal includes [its ID, diagnostic links and suggested action](#inspect-saved-goals).
Without the option `goals` is `null` and `unknown.goals` says why, as it does when the run stopped
before the proof was checked. `failures` holds one record per Lean error, or per goal a tactic
stopped on, located in the developer's file as in the text report:

```json
{
  "kind": "elaboration-error",
  "source": { "file": "/work/Proofs/SpanDrain.lean", "line": 37, "column": 54 },
  "message": "cil_loop_steps: target state not matched at pc 7: ...",
  "tactic": "cil_loop_steps",
  "stopped": false,
  "method": {
    "index": 0,
    "signature": "System.Int32 Examples.Loops::Drain(System.ReadOnlySpan`1<System.Int32>)"
  },
  "cil": {
    "pc": 7, "ilOffset": 19, "instruction": "brtrue.s IL_0002", "leanInstruction": null,
    "source": { "file": "Loops.cs", "line": 30, "column": 9 }
  },
  "state": {
    "reached": {
      "stack": "[CIL.Safety.Value.scalar (CIL.Value.i32 (BitVec.ofNat 32 view.length))]"
    },
    "expected": {
      "stack": "[CIL.Safety.Value.scalar (CIL.Value.i32 (BitVec.ofNat 32 (view.length + 1)))]"
    }
  },
  "missing": { "shape": "targetState", "residual": [] },
  "suggestions": ["state a fact in the reached form, or state the target in it"],
  "obligations": [],
  "unknown": {
    "cil.leanInstruction": "the walk is at the target's pc, so it steps no instruction",
    "obligations": "the goal the tactic was handed carries no obligation tag"
  }
}
```

`kind`, `resource` and `module` are as in `failed.json`. `tactic`, `stopped`,
`method`, `cil`, `state` and `missing` come from the failure record `CIL.Observe`
logged for the error; none is read from the error's prose. `--format json` checks the
proof with `import CIL.Observe` added at the start of its first import line,
which moves no other line or column, and with the Lean option `cil.diagnostics`
set; the observer then records each error a `cil_` tactic raised, and each goal
one left that Lean reports as unsolved, with `stopped` true (see
[PROOFS-STEPPING](PROOFS-STEPPING.md#observer-linter)). An `unsolved
goals` error with several such goals gives one failure per goal. `ilOffset` and
`instruction` are read from the manifest at that method and pc. `cil.source` is
the C# file, line and column of the last visible PDB sequence point at or before
the pc. The verifier uses the sequence points from `Symbols.lean` that it checked against
the matching portable PDB for this request, even when the proof omits `ExtractedSymbols`.
If the PDB is missing, stale, unreadable or ambiguous, a saved `Symbols.lean` can remain
on disk. The report keeps the IL position, sets `cil.source` to `null` and explains the
missing location in `unknown["cil.source"]`. For methods in referenced assemblies, the
report explains that the extraction reads symbols only for the selected assembly.
The shortened path in `cil.source.file` uses forward slashes for both path separators.
If several PDB documents share a path after that conversion, a goal or failure at that
path keeps its IL position and reports an ambiguous source location. Other documents
in the same method remain available. The verifier never substitutes an earlier location
for an ambiguous sequence point. An unreadable document table prevents source navigation
even when local names are available. [Blocker spans](#locate-a-compiled-blocker) retain
the full recorded path and distinguish the two separators.
`missing.shape` names the fact the step lacks, such as `unsafeAdd`, `spanValidity` or `targetState`.
A `call` or `callvirt` that enters a callee can report `calleeContract`.
An unlinked `call`, `callvirt` or `newobj` reports the shape of its runtime model's step, or `linkOrModel` when the lookup finds no model.
Class-instance steps can report `objectForm`, `objectSlot` or `objectAllocation`.
`residual` gives the terms to prove after rewriting with the proof's step equations and the `_ = .ok _` and `_ = .error _` facts in scope.
A side condition, such as an unfolded step a tactic could not close, has a shape when it names one
of these operations. A run stopped before its first instruction because the entry could not check
an object argument lacks `objectForm`, with the `formObject` of each object argument as its
residual. `obligations` lists the obligation tags of the goal that failed, or of the goals an
`unsolved goals` error lists, such as `invariant`.
`suggestions` is advice, kept apart from these facts. Every field left `null`
for lack of data, and an empty `obligations`, has its reason under `unknown`,
keyed by the field's name; an error without a failure record, such as Lean's
own, says so there. The message is Lean's error as printed; the tactic is the
one the error names, also when it ran inside another tactic's expansion, such
as the `cil_loop_steps` that `cil_loop_continue` runs.

### Trace the proof's steps

`leancil verify ... --trace` checks the proof with `import CIL.Observe` added as
for `--format json` and `trace.CIL.step` set, so the observer logs each step the
proof takes, whichever tactic or term took it: its pc and instruction, the
source line when the proof imports `ExtractedSymbols`, the lemmas applied, the
hypotheses its proof used and what changed, then for each `cil_` tactic the
number of steps it took and the obligation tags of the goals it left (see
[PROOFS-STEPPING](PROOFS-STEPPING.md#observer-linter)). The text report
prints them in full under `Trace (N entries):`, after and apart from the proof's
`Lean messages`; the JSON report lists them in `trace`, each with its location
and text. Without `--trace`, `trace` is `null` and `unknown.trace` says why, as
it does when the run stopped before the proof was checked. A traced result is
cached apart from an untraced one.

### Batches

`leancil verify-batch requests.json --format json` prints one JSON document on
stdout instead of the per-request lines: `schema` 1, the `passed` and `failed`
counts, and `requests`, each with its `expect`, its `status` (`verified`,
`rejected` or `failed`) and the `report` that `verify --format json` prints for
it. `--trace` traces every request's proof, after its line in the text report
and in each `report` in JSON. The request manifest, the other options and what a batch shares are
in [batch verification](CONSUMERS.md#batch-verification).

## Export contracts

`leancil export-contracts manifest.json [--output Lib.leancil.contracts] [--bundle directory]`
checks a library's selected contracts and writes their bound sidecar. See
[Publishing verified contracts](CONSUMERS.md#publishing-verified-contracts) for
the manifest, exact theorem guarantee, export restrictions, source bundle and
[assumed contracts](CONSUMERS.md#assumed-contracts-of-native-backed-or-managed-methods) of native-backed
or managed methods. All exports must pass before the sidecar is published.

## Verify with imported contracts

After import-aware extraction, `leancil verify output --proof Caller.lean` checks
the caller under the published contracts. `--proof-root` uses the same interface
audit for a consumer package. `--fresh` can use an empty `LEANCIL_CACHE_DIR`; no
library implementation proof source, artifact or full bundle is required.
[Contract interfaces](CONTRACT-INTERFACES.md) gives the `extract` options and required pins, the
sidecar schema and its checks, and the form the caller theorem must have.

A `verified.json` contains `imports[]` with `acceptedVia` set to
`published-certification`, the implementation SHA-256, interface digest,
certification theorem/statement/digest, `sidecarSha256`, `certificationAuthenticated`
(always `false`: no pinned digest covers the certification text) and deployment
obligation. CLI output prints the certification as an unauthenticated sidecar
record with its sidecar SHA-256, and the obligation. The caller theorem is
conditional on those imported contracts.

An import that relies on an [assumed contract](CONTRACT-INTERFACES.md#assumed-contracts),
directly or through a proved export's `assumedDependencies`, has `acceptedVia` set to
`assumed-contract` and lists them in `assumedContracts`; a directly assumed import carries the publisher's
`assumption` in place of the certification theorem, statement and digest, which are `null`.
`verified.json` lists every assumed contract in top-level `assumedContracts`, and the assumed
`contractDependencies` nodes say so too. CLI output starts `Verified assuming unproved contracts`
and prints each assumption, and `--format json` adds `assumedContracts` beside `result`.

`--force-full-verify` freshly checks the selected library implementations and discharges those
imports in a concrete linked CIL theorem; `--full-artifact Lib=directory`, repeatable, selects a
relocated copy of a published source bundle.
[Independent imported-library verification](FULL_VERIFICATION.md) states the checks, the supported
source format and the trust boundaries.

Reference-only extraction is an authoring input. Verification checks its caller
proof, then exits with status 1 and an authoring-only diagnostic. It does not
write `verified.json` or publish a successful proof receipt.

## Exception documentation lint experiment

Run `leancil lint-exceptions artifacts/Method --documentation Assembly.xml`
after extraction. The command checks the extraction again, then writes
`artifacts/Method/exception-lint.json`. It does not verify a theorem or write
`verified.json`. Drift is diagnostic and does not change the command exit code.
Malformed documentation or stale extraction fails and removes an old lint report.

The report keeps potential modeled sites and XML declarations separate. It
compares the selected entry's declarations with its profile-reachable method
closure. It includes folded exception constructors, a reachable `ldnull` immediately before
`throw`, integer divide/overflow, signed Abs, X86
DivRem and span indexing faults. For an arithmetic or span fault, the site's origin includes the IL
offset, opcode and operand. A call operand names the overload. Clamp invalid bounds remain a model
fault without a CLR exception mapping. Memory faults, invalid
states, unsupported operations and fuel exhaustion have no CLR name here.
The lint is a conservative site analysis. It does not prove feasibility under a
contract, exception conditions, or complete runtime behavior.

XML must contain the selected compiler member ID and matching assembly name.
Unresolved cref, include and inheritdoc need expansion first. The supplied XML
hash identifies bytes; it does not prove that they came from the DLL build.
No documentation text becomes evidence or a contract premise.

## Editor workspace

```text
leancil workspace assembly.dll method --profile profile --proof proof.lean [--theorem name]
    [--proof-root package] [--assembly identity] [--assume-initialized Namespace.Type]...
leancil workspace --remove key-or-method [--profile profile] [--proof-root package]
leancil watch [package] [--project app.csproj]... [--configuration name] [--once] [--goals]
    [--format text|json]
```

`workspace` generates the method's extraction into the proof's Lake package as the modules
`Extracted.KEY` and `ExtractedSymbols.KEY`, so the proof file shows live goals in the editor, and
prints the import to use. KEY names the method and digests its assembly name, signature, profile
and initialization assumptions, so each method has its own module. Run it again after rebuilding
the assembly, then restart the file in the editor.

| Option | Meaning |
| --- | --- |
| `--profile` | The execution profile, as for `extract`. This option is required. |
| `--proof` | The proof file to open in the editor. This option is required. |
| `--theorem` | The theorem `watch` verifies; without it `watch` only refreshes the editor modules. |
| `--proof-root` | The Lake package. The default is the nearest package above the proof; a proof outside any package gets one beside it. |
| `--assembly`, `--assume-initialized` | As for `extract`. |
| `--remove` | Drop one recorded selection, named by KEY or by a method selector that names one recorded profile (add `--profile` when it names several), from the package given by `--proof-root`, by default the one holding the current directory. Its record, both modules and their Lake outputs are deleted; nothing is rebuilt. |

`watch` rebuilds the C# on change, refreshes changed extractions and repairs missing
editor imports and indexes. It runs `verify` for proofs whose inputs changed.
See [watch results](CONSUMERS.md#watch) for the `refreshed` and `cachedFailures` fields.

After a failed C# build, `watch` marks every proof stale and removes its generated extraction
and symbol modules, including their Lake outputs. The proof files and selections stay in place.
A fresh proof check fails at the missing import. If a locked file prevents cleanup, `watch`
reports the path on standard error. A locked source or compiled module can still supply
the old extraction. An open editor can display old goals until you restart the file.

A successful rebuild restores the modules and rechecks every selected proof. If one method
disappears or fails extraction, `watch` removes only that selection's generated modules.

Without a matching portable PDB, `workspace` and `watch` keep the method's `Extracted.KEY`
module and remove its `ExtractedSymbols.KEY` source and Lake outputs. Proofs that import
the symbols need a matching PDB. Refreshing with that PDB restores the symbol module.

| Option | Meaning |
| --- | --- |
| `package` | The Lake package `workspace` used. The default is the current directory. |
| `--project` | A C# project to build and watch; repeatable. |
| `--configuration` | The build configuration. The default is `Release`. |
| `--once` | Run one cycle; exit `1` unless every proof verified or names no theorem. |
| `--goals` | Print each proof's open goals every cycle. |
| `--format json` | Print each cycle as one JSON line. |

Run `verify` on the same files for a certificate; editor checking gives none. The package layout,
the editing loop, the watch statuses and the certification step are in [proof-authoring
workspace](CONSUMERS.md#proof-authoring-workspace).
