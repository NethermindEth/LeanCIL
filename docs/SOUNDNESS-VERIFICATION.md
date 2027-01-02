# Trusted verification and artifact integrity

<!-- audience: maintainers -->

## Trusted computing base

The [trust table](SOUNDNESS.md#trusted-components-and-deployment-assumptions) identifies the
trusted components. Lean's admitted foundational axioms are `propext`, `Quot.sound` and
`Classical.choice`. Delivered correctness proofs cannot depend on sorry, custom axioms, native
proof evaluation or unchecked summaries. `rfl`, `decide` and `decide +kernel` produce
kernel-checked evidence. Build failure, missing audits or proof-resource exhaustion cannot produce
a successful receipt.

Extraction reads compiled CIL, not a proved source-level semantics. Correspondence between the
model and actual CLR/JIT/hardware behavior remains assumed. The user's specification and its
quantifiers/preconditions determine the theorem's practical meaning.

## Preparation and shared infrastructure

| Mechanism | Required binding | Authority it does not provide |
| --- | --- | --- |
| Certified framework | CIL sources, the library view of `lakefile.toml`, platform, pinned Lean tools, producer manifest and independent trusted digest | Rehashing an untrusted artifact does not certify it. Transport must preserve its bytes. CI reuse skips replay only for a producer that ran reviewed producer code (a push on main, or a PR into main leaving the producer paths as its merge base has them), which replayed every module. |
| Source-only extension | Existing sources/configuration/artifacts unchanged; added sources cannot shadow modules; stability checked before publication | Added helpers have no certified declarations until their ordinary compilation, replay and audit. |
| Incremental preparation | Authenticated donor and matching configuration; affected declarations rebuilt and required replay performed | Import analysis alone is not proof that arbitrary elaborator dependencies are tracked. |
| Factored extraction modules | Deterministic source transformation, exact regenerated input hash, compiled graph, stability and certificate audit | No proved Lean source-transformation theorem; module names alone grant no trust. |
| Import location resolution | Selected sidecar/DLL bytes checked against independent pins by extraction | deps.json, assets, RID graphs and location attributes are discovery inputs and are not evidence. |

One kernel check per external identity proves that its emitted bytes encode the quoted text. It does
not prove that metadata decoding serialized the intended assembly identity. Preparation and distribution
commands belong in [CI operation](CI.md) and [validation](VALIDATION.md).

## Artifact integrity

The extractor reads assembly bytes without executing them. Selection and validation bind assembly
identity, target framework, Release metadata, method/type signatures, layouts, profiles and
reachable instructions. Ambiguous method selection fails before unsupported candidates can be
filtered out. Assembly SHA-256, MVID, canonical identity, extractor hash and generated-source
hashes bind artifacts. These checks establish identity and consistency, not semantic correctness of
the extractor.

Verification requires regenerated extraction, compiled proof dependencies, kernel replay,
extraction certificate audit, selected theorem audit and final source/artifact stability. Generated
code and proofs use isolated module roots. A failed attempt removes its previous output report.
A run of Lean, Lake or the audit executable that prints an internal error, such as a panic in a
tactic, fails even when the process exits with `0`, so a report is written only from runs whose
tactics never continued on a default value. The kernel checks every proof term regardless, and
this check keeps a verified result free of internal errors in the tools that produced it.
Verification settings select the theorem but are not evidence. Reports record the actual audited
statement, inputs and library identity; their prose is not an independent specification.

| Operation | Guarantee | Limit |
| --- | --- | --- |
| `leancil verify` | Full verification workflow for the selected theorem | Theorem hypotheses and runtime assumptions remain obligations. |
| Repository `--check` | Recorded selection and input/artifact identity | No kernel rerun and no signature against an attacker controlling the report/toolchain. |
| `leancil check` | Extraction artifact integrity | No user-theorem verification. |
| `leancil list` | Metadata method discovery | Listing does not imply admission or correctness. |
| `audit-library` | Kernel-replayed compiled declarations and namespace theorem audit | Not proof that a package build directory was compiled from its current sources. |
| `verify --deep-checks` | Kernel-checked binding of the extraction's method bodies and carried metadata rows to assembly files with stated digests | Covers only the items it reports as reconfirmed; every fact it does not check stays trusted and is reported as not covered, and all pinned images require consumer-stated digests. The meaning of the audited statements rests on the `StrictBinding` sources and the Lean toolchain, whose hash and version the report prints. |

`Extracted.signatures` selects method indices and is hash-bound. It lists the `signature` of each
`methodEvidence` record, which `TranslationValid` equates with the full name the method's
`MethodDef` row spells.
Bindings are kernel-checked against the actual program. PDB names and locations are similarly
untrusted selection aids: they cannot change `Extracted.lean` or its translation evidence.
Proofs importing `Symbols.lean` compile/replay it and bind its hash; forged names cannot make the
kernel prove a different statement. PDB bytes are not covered by the assembly hash.

### Cached artifacts and fingerprints

Certified framework artifacts are read-only inputs to private proof sessions. Local receipts
authenticate manifests; supplied manifests require independent trusted digests. Receivers also
check source/toolchain identity and rely on authenticated transport for base-byte integrity.
For a downloaded framework, [`InstallReleasedLibrary`](../scripts/Verification/LibraryCache.cs)
requires the descriptor's library key to match the installed sources, platform and Lean tools.
The tool accepts schema 2 downloads only from the [official workflow](CI.md#maintenance-and-releases)
on a push to `main` or the matching `v*` tag. It checks the framework source key and Lean version.
For both schemas, it checks the ZIP and manifest against the trusted descriptor in the tool package
or a separate pin, then replays the modules before issuing a local receipt. An identical framework
source key permits reuse across commits. Each ZIP still requires its own digest.

Installed tools and certified base files are not continuously rehashed. A concurrent writer able
to replace them, the driver or the checker is outside the model.

For a consumer refutation, the authenticated proof receipt retains the audited program and
method index. On a cache hit, the verifier resolves that index in the current checked extraction.
Both the certificate and the failure report name the assembly and digest of that method, including
a callee in a referenced assembly. The verifier rechecks the extraction and inputs before reporting
the result.

Consumer support reuse requires authenticated receipts, matching source and compiled-import
closures, file hashes and unchanged artifacts after building. Imports of `Extracted` and
`ExtractedSymbols` do not gain extraction-independent reuse authority. Restored
extraction-dependent support modules and closed generated certificates still undergo required
kernel replay when proof checking. Certificate/theorem audits and extraction regeneration remain
mandatory.

The deep checks state their theorems with the `StrictBinding` modules of the certified library,
which builds and kernel-replays them with `CIL` and whose key binds their sources. Before a deep
run uses them, it rehashes the library's compiled modules against the library manifest, and it fails
if a session module takes the place of one of them or if any of them, or their sources, change.

A deep result is published only after its whole request succeeds. Its key binds the certified
environment and extraction key, the certified StrictBinding sources and the toolchain, the generated
sources with the image bytes they hold, the pins and requests, and the content hash of every part of
every compiled module the generated modules import, transitively, outside the Lean toolchain. The
closure is read from compiled import headers and resolved in search-path order, as Lean resolves it;
it holds the extraction, StrictBinding and `CIL` modules and no contract interface,
`ExtractedImports` or proof module. A restored result skips build and kernel replay of the generated
modules, since its publisher replayed those bytes against the same imported bytes; their theorem
audit runs on every request. Under `--proof-root` the environment is the verifier and the certified
library. A process hashes each certified library part and reads its header once; its later requests
check the library's file lengths and write times instead.

The single-file verifier builds and audits a proof's support imports, which are those that the opened
library's authenticated manifest does not hold. Their audit key binds the audit schema, verification
policy, certified library identity, extraction identity digest, ordered support imports and support
source hashes. The digest comes from the extraction identity already read for verification.
Support results are reusable only for the same extraction identity. A changed extraction
misses entries certified for a different extraction.

Canonical fingerprints deserialize every available olean part with the pinned Lean toolchain,
remove only the diagnostic `Lean.Linter.lintLogExt`, and reserialize. Constants, private
declarations, import modifiers, other extensions and source paths in definitions remain covered.
Canonical files are temporary hash inputs and are never proof artifacts. A changed fingerprint
invalidates dependents.

Normalization receipts bind module name, compiled-part presence and hashes, normalization policy,
toolchain and auditor identities. Local receipts additionally bind the verifier binary; portable
producer tables are covered by independently trusted certified manifests. Raw input/tool stability
is checked around normalization and publication. These caches reproduce fingerprints, not proof
success or source provenance. Fresh/disabled-cache requests bypass local normalization receipts.

Tracked environment keys cover Lean/Lake/elan configuration. Elaborator-specific dependencies on
other variables need `LEANCIL_CACHE_ENVIRONMENT` or `--fresh`. Kernel replay validates the output
when first certified; it does not infer every environmental dependency of arbitrary elaborator
code.

### Batch isolation

Identical generated CIL may share build/replay work. Other requests share only certified
extraction-independent support. Support scheduling scans source imports, but the compiled import
graph and replay determine trust. Unrecognized import syntax and failed optional prebuilds fall
back to ordinary group work; they cannot certify unfinished modules.

Each request's audit loads its own replayed closure without running code, notations or elaborators.
A replay failure in that closure or its extraction certificate fails the request. Every
non-certified module built in a workspace is replayed before its outputs are shared.

## Theorem audit

Lean proof/publisher source can execute macros, elaborators, instances, `run_cmd` and initializers.
`leancil-audit`, built before proof elaboration, imports replayed oleans with extensions disabled.
It executes no proof-source code and places pinned toolchain modules ahead of proof search paths.
Replay and the audit read each module from the first search-path entry that holds it, so a staged
contract interface may share its root namespace with the consumer's own modules. They scan a
directory that the search path lists more than once only under its first entry.
It requires theorem declarations, structurally compares explicitly required types/values without
unfolding or instance resolution, and computes axiom closure by walking declaration bodies rather
than trusting stored summaries. Namespace audit requests must match at least one theorem.
See [the auditor](../CIL/OleanAudit.lean) for the request/result formats.

Auditing is sound only for bytes accepted by kernel replay; it is not type checking. Isolated
replay follows the pinned Lean checker, including private parts, and uses separate target
environments. The driver binds compiled inputs, replayed files and audited files with identity and
stability checks. Certified modules can be exempt only under their authenticated closure policy.

The statement display of `verify` runs in a Lean process that imports the proof's modules and so
executes their initializers. No check reads its output. Inputs, sources and compiled artifacts are
compared after it, so a change it left is rejected. The report and the cached results are written
only then, from values and files that this comparison covers. The display runs beside kernel replay
and the audit only when no compiled module exists beyond the certified library and what the checked
extraction generates. With support modules, contract interfaces or `ExtractedSymbols`, and always
with `--proof-root`, it runs after the audit.

Hashes do not contain a malicious build that leaves a process running or replaces tools between
checks. Untrusted source needs a disposable container/account, restricted writable state and
process-tree termination before verification continues. Nothing that build could modify may be
trusted afterwards. Printed theorem text also needs care: notation is disabled, but numeral
instances can affect interpretation; exact statements are guaranteed only where structural audit
explicitly checks the expected type. A type whose builtin notation, such as `-1`, `/` or `bif`,
has no formatter without imported attributes is printed as the raw expression instead.
