# Consumer packages and batch verification

Read this page when you keep your proofs in your own Lake package. It covers verifying a package
(`--proof-root`), catalogs and batches, the editor workspace and `watch`, what verification
caches and replays, library audits, and publishing or importing verified contracts. Single
commands and their output are in the [CLI reference](CLI.md).

| Task | Section |
| --- | --- |
| Check selected C# methods for likely extraction problems | [C# source diagnostics](#c-source-diagnostics) |
| Verify a proof that imports your own modules | [Consumer proof packages](#consumer-proof-packages) |
| Check one method of a C# project | [Run a project proof](#run-a-project-proof) |
| Declare proofs directly in a C# project | [Project proof items](#project-proof-items) |
| Verify every method, profile and proof of a project | [Run a proof catalog](#run-a-proof-catalog) |
| Split a catalog over CI jobs and check that every job passed | [Plan jobs](#plan-jobs) |
| Verify a catalog on every pull request | [Reusable GitHub Actions workflow](CONSUMER-CI.md) |
| Generate proof sources from a table of variables | [Binding catalogs](#binding-catalogs) |
| Verify a list of existing extractions | [Batch verification](#batch-verification) |
| Compile proofs without certifying them | [Check compilation](#check-compilation) |
| Edit a proof with live goals | [Proof-authoring workspace](#proof-authoring-workspace) |
| Share compiled support between machines | [Portable support across machines](#portable-support-across-machines) |
| Audit a Lean library's theorems | [Library audits](#library-audits) |
| Publish contracts for callers in other assemblies | [Publishing verified contracts](#publishing-verified-contracts) |
| Verify a caller against published contracts | [Published contract imports](#published-contract-imports) |
| Write consumer proofs with `bind_entry`, static spans and snapshot walks | [Consumer proof API conventions](#consumer-proof-api-conventions) |

## Run a proof catalog

Use `gates` with a project for one method or a list of [project proof items](#project-proof-items).
Use [a JSON manifest](#run-a-manifest) for custom profiles, variants or multiple projects.

### Run a project proof

For one method and an existing [proof package](#consumer-proof-packages), pass the project,
method signature, proof file and theorem directly to `gates` in one command.

```sh
leancil gates Library.csproj --method "Methods::Add(ulong,ulong)" \
  --proof Proofs/Add.lean --theorem Add.correctness --format json
```

Paths are relative to the working directory. LeanCIL uses the nearest `lakefile.toml` or
`lakefile.lean` above the proof. The project must use the .NET SDK and declare `net11.0` in
Release. Pass `--framework net11.0` when the project declares several frameworks. For example,
this command checks the .NET 11 build of a library targeting `net10.0;net11.0`.

```sh
leancil gates Library.csproj --framework net11.0 --method "Methods::Add(ulong,ulong)" \
  --proof Proofs/Add.lean --theorem Add.correctness --format json
```

LeanCIL supports `net11.0`. You can omit `--framework` for a single target. LeanCIL reads
the declared frameworks before selecting one. MSBuild restores and builds only the chosen
target. That target must produce a DLL and have no project references. Its conditional
`AssemblyName` determines the output name. To run [C# source diagnostics](#c-source-diagnostics)
in this build, reference the prebuilt analyzer DLL.

Each run builds under `.work/leancil/Library.csproj/build` beside the project, leaving the
ordinary `bin` and `obj` directories in place. LeanCIL extracts the method with the scalar
profile and checks the named theorem as one production row. The project directory under
`.work/leancil` contains `requests.json` and a `production` directory for the extraction and
`verified.json` certificate. Each run replaces that row. A build, extraction or proof failure
reports its stage and leaves no certificate. Use separate checkouts for concurrent runs on
the same project.

The [verification options](#run-a-manifest) include `--check` for compilation alone and
`--results` for a report.

### Project proof items

To verify several methods of one project, add a `LeanCILProof` item for each handwritten proof
in the `.csproj` file. For example, add this group directly under `Project` in `Library.csproj`.

```xml
<ItemGroup>
  <LeanCILProof Include="Proofs/Add.lean" Name="add"
                Method="Methods::Add(ulong,ulong)" Theorem="Add.correctness" />
  <LeanCILProof Include="Proofs/Subtract.lean" Name="subtract"
                Method="Methods::Subtract(ulong,ulong)" Theorem="Subtract.correctness" />
</ItemGroup>
```

```sh
leancil gates Library.csproj
leancil gates Library.csproj --only add
leancil gates Library.csproj --plan 2 --format json > plan.json
```

Use the project path in place of `manifest.json` for [selection and planning](#plan-jobs),
running a group and checking results. Each item produces a `<Name>/scalar/production` row.
Names must be unique even when compared without case. The project must declare `net11.0`
in Release. LeanCIL uses the [project build](#run-a-project-proof) and writes rows under
`.work/leancil/Library.csproj/gates`. Passing `--proof` and `--theorem` with `--method`
checks that explicit proof alone.

For a multi-target project, pass `--framework net11.0` when verifying or planning the
declared proofs. You can combine it with filters such as `--only` or `--changed`.

```sh
leancil gates Library.csproj --framework net11.0 --only add
leancil gates Library.csproj --framework net11.0 --plan 2 --format json > plan.json
leancil gates Library.csproj --plan-group plan.json job-1 --results results/job-1.json
```

An explicit target appears in `selection.framework` and contributes to the project digest.
`--plan-group` and `--require-results` read it from the plan. A conflicting option or a plan
whose recorded target no longer matches the digest fails. Static planning reads the proof
items without evaluating MSBuild. If a group reports that the project needs a framework,
rerun `--plan` with `--framework net11.0`. The build checks the project's declared frameworks,
conditional assembly name and references for the selected target.

Declare each item in an unconditional top-level `ItemGroup` with exactly the four literal
attributes above. LeanCIL reads the selected project file directly. Imported files and MSBuild
evaluation do not supply proofs. Conditions, child metadata, expressions, wildcards and item
lists in declarations are errors. Use a project-relative `Include` with forward slashes and
no links, `.` or `..` components. Each proof must exist in the same
[Lake package](#consumer-proof-packages) at or below the project directory.

### Run a manifest

```text
leancil gates manifest.json [--method name] [--profile name] [--only id-prefix]...
    [--changed path]... [--check] [--fresh] [--rebuild-library] [--trace] [--parallel count]
    [--results results.json] [--format text|json]
leancil gates manifest.json --plan count [--costs results.json]... [selection options]
    [--format text|json]
leancil gates manifest.json --plan-group plan.json group [verification options]
leancil gates manifest.json --require-results directory --plan plan.json
```

`leancil gates` builds, extracts and verifies an explicit catalog of methods, their proofs and
regression variants in one run. It verifies production and the variants not compared with it as
one [batch](#batch-verification), then the variants whose statements are compared with production's
as a second batch.
Assembly, project, `proofRoot`, `outputRoot` and custom `@profile.json` paths are relative to the
manifest; proof and template paths are relative to `proofRoot`. Each profile of each variant gets
its own extraction and result in `<outputRoot>/<gate name>/<profile hash>/<variant name>`, where
the gate's own assembly is the variant `production`. That variant under that profile is a row,
whose id is `<gate>/<profile>/<variant>`. `<outputRoot>/requests.json` lists the requests of both
batches; the statement each compared request is checked at is not part of it.

```json
{
  "schema": 1,
  "proofRoot": "verification",
  "outputRoot": "artifacts/gates",
  "generatedRoot": "Generated",
  "templates": {
    "witness": { "path": "Refutation.lean.in", "values": { "LEFT": "1", "RIGHT": "1" } }
  },
  "profiles": { "server": "@profiles/server.json" },
  "projects": {
    "fixture": {
      "path": "fixtures/Arithmetic.csproj",
      "assembly": "Arithmetic.dll",
      "properties": { "Configuration": "Release", "FixtureCase": "Production" }
    }
  },
  "gates": [{
    "name": "add",
    "build": { "project": "fixture" },
    "method": "Arithmetic::Add(ulong,ulong)",
    "profiles": ["scalar", "x64-v3", "server"],
    "proof": "Add.lean",
    "theorem": "Add.correctness",
    "variants": [{
      "name": "commuted",
      "build": { "project": "fixture", "properties": { "FixtureCase": "Commuted" } },
      "expect": "certifies",
      "program": "different",
      "proof": "Commuted.lean",
      "theorem": "Commuted.correctness"
    }, {
      "name": "wrong-carry",
      "build": { "project": "fixture", "properties": { "FixtureCase": "WrongCarry" } },
      "profiles": ["scalar"],
      "expect": "rejected",
      "program": "different",
      "refutation": {
        "template": "witness",
        "theorem": "Witness.refuted",
        "values": { "RIGHT": "2" }
      }
    }, {
      "name": "vector-only",
      "build": { "project": "fixture", "properties": { "FixtureCase": "VectorOnly" } },
      "profiles": ["scalar"],
      "expect": "unchanged",
      "program": "same"
    }]
  }]
}
```

Gate, variant and project names use letters, digits, `_`, `.` and `-`; gate and variant names
must be unique ignoring case. A variant cannot be named `production`, and `profiles` must not
repeat a profile. Unknown manifest properties are rejected. A gate may also give
`initializedTypes` and `typeArguments`, with the meaning of the `extract` options
`--assume-initialized` and `--type-argument`, the contract import keys below, and
`interfaceContracts` and `interfaceSources`. These list the `--assume-interface-contract` and
`--assume-interface-source` values respectively. Source paths are relative to the manifest.
A change to a named interface source selects the gate with `--changed`.

| Key | Meaning |
| --- | --- |
| `assembly` or `build` | Exactly one per gate and variant: a built assembly, or a project of `projects` to build. |
| `projects.<name>` | The project's `path`, the file name of the `assembly` it builds and default build `properties`. |
| `build.properties` | Build properties that replace the project's defaults of the same name. |
| `expectedContract` | The reviewed contract constant and its [closure digest](#pin-a-reviewed-contract). Applies to production and every proof or refutation of a variant. |
| `variants[].profiles` | A nonempty subset of the gate's profiles; the default is all of them. |
| `variants[].expect` | `certifies`, `rejected` or `unchanged`; see the table of verdicts below. |
| `variants[].proof`, `variants[].theorem` | Given together, they replace the gate's proof and theorem for the variant. `proof` is a path, or a `template` and optional `values` as for a refutation. |
| `variants[].statement` | `independent` lets a `certifies` variant verify a theorem other than production's statement, such as one that accepts a witness. It is never the default. |
| `imports`, `importImplementations`, `importSha256`, `importInterfaceSha256` | [Contract imports](CONTRACT-INTERFACES.md) of the gate, as the `extract` options `--import`, `--import-implementation`, `--import-sha256` and `--import-interface-sha256`: a list of sidecars and three objects keyed by assembly simple name. Paths are relative to the manifest. Every variant of the gate extracts with them. |
| `assumptions` | Path to the [assumed contracts](CONTRACT-INTERFACES.md#assumed-contracts-of-the-extracted-assemblys-methods) file, relative to the manifest. Omitting the key or setting it to `null` inherits `defaults.assumptions`. Use `""` to clear the default and extract the helper bodies. A change to the file or a module it names selects each gate using it under `--changed`. |
| `references` | A list of [referenced assemblies](CLI.md#extract-from-referenced-assemblies) relative to the manifest. Every variant passes these DLLs to `extract --reference`, which pins each DLL's identity, MVID and SHA-256 for replay. A gate can replace the default list with `[]`. |
| `variants[].initializedTypes` | Replaces the gate's list. |
| `variants[].program` | `same`, `renamed` or `different`: how the variant's program must relate to production's. Required with `unchanged` or `programOf`. |
| `variants[].programOf` | Another variant of the gate whose extraction `program` compares with instead of production's. It must run under the same profiles. |
| `variants[].refutation` | Required when `expect` is `rejected`: a `theorem`, and a `proof` or a `template` with optional `values`. |
| `templates.<name>` | A template's `path` and default `values`; a use that names it merges its own `values` over these. |
| `profiles.<name>` | An `@file` execution profile, relative to the manifest, that gates and variants name by `<name>`. |
| `generatedRoot` | Required with any template: the directory under `proofRoot` that receives instantiated proofs. |
| `defaults` | `assembly` or `build`, `references`, `assumptions`, `initializedTypes`, `typeArguments`, `interfaceContracts`, `interfaceSources` and the contract import keys for every gate that does not give its own; each key is taken separately. |
| `selection.all`, `selection.ignore` | Path prefixes, relative to the manifest, for `--changed`: a path under an `all` prefix selects every row, and one under an `ignore` prefix selects nothing. The two lists must not overlap. |
| `catalogs` | [Binding catalogs](#binding-catalogs), relative to the manifest, each of whose generated gates is a gate of this manifest. |

`gates` builds each distinct project and property set once with `dotnet build`, into
`<outputRoot>/builds/<key>/`. It sets `BaseOutputPath`, `OutputPath` and `OutDir` to that
directory's `bin/`, and `BaseIntermediateOutputPath`, `IntermediateOutputPath` and
`MSBuildProjectExtensionsPath` under its `obj/`, as global properties that a
`Directory.Build.props` cannot override, and uses the project's `assembly` from `bin/`. Property
names are MSBuild identifiers other than those paths, and values hold no `;`, `,`, `%` or quote.
Global properties also reach referenced projects, so a project built this way should not
reference other projects, and a multi-targeted project should select one framework with a
`TargetFramework` property. A build failure fails every variant that uses it; the other variants
still run. The build runs the consumer's project, which is executable code like its Lake package.

A gate that a catalog generates takes its production assembly or build from `defaults`.
The family's optional `gate.variants` list applies unchanged to every row. Its paths and project
names use the same rules as variants listed directly in the manifest.
No gate the manifest lists may name a method that a catalog generates; give a different proof for
one of a catalog's rows as a `handwritten` entry of the catalog. `gates` writes the sources of
every catalog, then every template-generated proof, before it reads or hashes any proof source,
so a manifest with catalogs needs no generated file beforehand. Each catalog's `generatedRoot`
must lie under `proofRoot`, outside the directories verification skips, and must not overlap the
manifest's `generatedRoot` or another catalog's.

A named profile is a custom profile file that results, generated paths and `--profile` call by its
name, while extraction reads the file. The name must not be a built-in profile name, retired ones
included.

`program` compares the variant with production or the selected `programOf` variant on the same
profile. For each method in program order, the gate compares its original and specialized raw
body and the complete decoded method, including computed layouts, links, locals and static field
sites. The comparison ignores packaging metadata that execution semantics do not read: each
method's own metadata token, declaring owner, visibility and implementation flags (such as
`AggressiveInlining`), callee tokens and local callee names at sites whose link targets a method
within the compared program (or that decode to `unadmitted` under the profile), the tested
assembly's scope and version, program-wide static-field identity hashes (retaining exact aliasing
between sites), and struct layout declarations that do not change computed field offsets, sizes,
alignments, storage types or `byRefLike` (such as `Sequential` vs `Explicit` layout kind and
interface lists). Even for a single caller, a CoreLib constructor row that an exception
construction appends after the local methods compares by its CoreLib definition and its decoded
method, and a row where the other program has a local method gives `different`. The gate compares
method signatures separately. Equal bodies and signatures give `same`. A signature change alone
gives `renamed`, and a body or computed layout change gives `different`. A mismatch stops the
variant at `program comparison` before proof checking.

A template is a text file under `proofRoot`, or the name of a `templates` entry, whose `values`
the use's own `values` replace name by name. A `template` string that names an entry refers to
the entry, otherwise to a file. Each value is either a string (for `@NAME@`) or a JSON array of
objects whose properties are themselves template values (for `@for NAME@ ... @end for@` or
`@for NAME sep "TEXT"@ ... @end for@`, where `TEXT` supports `\"`, `\\`, `\n`, `\r`, and `\t`).
`gates` recursively expands each `@NAME@` and `@for` block in the text and in replacement values,
and changes nothing else. A `@for` or `@end for@` directive alone on a line (apart from spaces or
tabs) consumes its whole line and line break so multi-line loops leave no blank lines; inline
directives strip nothing. Inside a `@for` body each entry's keys shadow enclosing variables, and
outer placeholders expanded inside the body see the entry's scope. A placeholder without a value,
a type mismatch between `@NAME@` and `@for NAME@`, an unclosed `@for` or stray `@end for@`, a
cyclic reference, or an unused value at top level or inside a list entry fails the variant at
stage `refutation template` or `proof template`.
Before any proof request is built or any source is hashed, it writes the result with LF endings
to `<proofRoot>/<generatedRoot>/<gate>/<profile>/<variant>/Refutation.lean` or `Proof.lean`, so
the instantiated text is a consumer source like any other. A profile file given directly as
`@file` is named by a hash of its path there. The tool writes and deletes only those exact files,
refuses to write through a link, and rejects a `generatedRoot`, gate, profile or variant directory
that verification excludes (see [limits](#limits)). A generated proof is verified like any other
proof.

```text
import Extracted
import CIL.Safety.MethodContract
open CIL.Safety
/-- Production's contract: the wrapping sum, preserving caller storage. -/
def Witness.contract : MethodContract (CIL.W64 × CIL.W64) where
  args input := [.scalar (.i64 input.1), .scalar (.i64 input.2)]
  pre _ _ := True
  footprint _ := []
  post input initial final values :=
    final = initial.enterActivation ∧ values = [.scalar (.i64 (input.1 + input.2))]
/-- The witness inputs make the extracted method return other than their wrapping sum. -/
theorem Witness.refuted : Witness.contract.Refuted Extracted.program 0 :=
  .of_return (input := (@LEFT@, @RIGHT@)) (initial := Memory.empty) trivial
    (rfl : invoke Extracted.program 16 0 [.scalar (.i64 @LEFT@), .scalar (.i64 @RIGHT@)] Memory.empty = .ok _)
    (by rintro ⟨-, out, rfl, -, wrong⟩; revert wrong; decide)
```

For concrete safety invocations or refutation witnesses over methods with aggregate homes or large
frames, prove a decidable observation of `invoke` with `(by decide +kernel)` (for example
`(by decide +kernel : (invoke ...).map Prod.snd = .ok ...)` via `invoke_ok_observation_unique`)
instead of `rfl`; raw `invoke ... = .ok (final, values)` includes `Memory`, which has no
`DecidableEq` instance, and elaborator `whnf` under `rfl` can exhaust memory or heartbeats where
kernel reduction completes in seconds.

Production's theorem states `MethodContract.Holds`, `OutcomeContract.Holds`,
`OutcomeContract.HoldsCLR` or `OutcomeContract.HoldsAtEntryCLR` of a contract, of
`Extracted.program`, at the index of the extraction's entry method, the method the gate names. It
may state that claim given assumed imports, as `HoldsGiven Extracted.program imports (fun linked =>
c.Holds linked index)`. The theorem audit reads that statement through definitions at its head,
and the index through definitions of a numeral such as `bind_method` declares, as for a
refutation. A production theorem that verifies but states
anything else, such as a helper lemma or a contract of a callee, fails at stage
`statement identity`, and its gate has no refutation to compare, so each of its `rejected`
variants fails at that stage too. A refutation states the matching `Refuted` with the same
arguments: a definite counterexample, as in
[Refute a contract](PROOFS-CONTRACTS.md#refute-a-contract).

A variant passes as follows:

| `expect` | Passes when |
| --- | --- |
| `certifies` | Its proof verifies against its extraction, as for production, at production's statement unless `statement` is `independent`. |
| `rejected` | Its refutation verifies against its extraction, with the same kernel replay and axiom audit as any theorem, at the `Refuted` form of production's contract statement, and its proof fails at proof checking. |
| `unchanged` | Its program comparison holds. No proof is requested. |

A build, extraction, program comparison or template failure, a missing proof, a child process that
exited with `0xC0000142` (`process-init-failed`), and a proof whose check printed an internal error
each fail the variant; none counts as a rejection. Before it builds or extracts a row, `gates`
removes the row's `verified.json` and `failed.json`, so a row that fails before its proof is checked
keeps neither from an earlier run. A `rejected`
variant's refutation and proof are requests on the same output, the proof last, so the output
keeps no `verified.json`: neither the proof's, which was rejected, nor the refutation's, whose
outcome is recorded in the results.

Production's theorem audit reports its statement `T` as a term in which each constant carries
the module that declares it, and a definition or theorem of production's own proof file is
replaced by its value. Production verifies first; the variants compared with it verify in a
second batch, where the theorem audit decodes `T` in the variant's replayed environment and the
kernel checks the variant's theorem at `T`, or its refutation at `T` with the contract's `Holds`
replaced by its `Refuted`. The check is
structural first and then definitional, so a variant may state `T` through definitions, such as
`Extracted.entryIndex` for `0`, that unfold to the same term. A constant of `T` that the variant's
environment lacks, or declares in another module, fails the check, and so does a check that
exceeds 200000 heartbeats. Name a definition the statements share from a module both proofs
import; a structure or inductive type declared in production's own proof file cannot be
compared. A failed comparison fails the variant at stage `statement identity`, removes a
certifying variant's `verified.json`, and the result shows both statements. When production does
not verify, its variants' statements are `unavailable` and they fail at that stage. `--check`
audits no statement, so it compares none. `verified.json` records production's term, and a
certifying variant's comparison, as `statementIdentity`.

| Option | Meaning |
| --- | --- |
| `--method name` | Select gates whose `method` contains this substring. |
| `--profile name` | Select one exact profile name. |
| `--only id-prefix` | Select the rows whose id is the prefix or starts with it and `/`; repeatable. A prefix that matches no row is an error. |
| `--changed path` | Select variants affected by a changed file; repeatable, relative to the working directory. |
| `--plan`, `--costs`, `--plan-group`, `--require-results` | See [plan jobs](#plan-jobs). |
| `--check` | [Compile only](#check-compilation); an error when a selected variant expects `rejected`. |
| `--fresh`, `--rebuild-library`, `--trace`, `--parallel` | As for [`verify-batch`](#batch-verification). |
| `--results results.json` | Write the manifest digest, the revision and one result per row, in manifest order. |
| `--format json` | Print one JSON document instead of the text lines. |

The results file is an object with `manifest`, the SHA-256 of the manifest and its catalog files
with LF line endings, `revision`, the output of `git rev-parse HEAD` in the manifest's directory
or `null`, and `rows`. Each row has its `id` and the [batch](#batch-verification) fields of the
variant's proof (`output`,
`proof`, `theorem`, `expect`, `status`, `stage`, `error`, `axioms`, `libraryBuild`, `failure`,
`elapsedSeconds`), where `status` is the variant's verdict, and `gate`, `profile`, `variant`,
`build` (`built`, `failed` or `null` for a given assembly), `extraction` (`extracted` or
`failed`), `program` (`passed`, `failed` or `null`), `refutation` and `statement`. `refutation`
is `null` or the refutation's `proof`, `theorem`, `status`, `stage`, `error`, `axioms` and
optional `failure`. When a row or refutation fails with `process-init-failed`, `failure` records
that kind and status lines include `, kind: process-init-failed`.
`statement` is `null` for production, an `unchanged` variant or a variant whose own leg did not
verify, and otherwise holds `status` (`same`, `different`, `unavailable` or `independent`) and
the `production` and `variant` statements as the theorem audits print them. When a variant fails
before its proof is checked, `stage` and `error` name that step. An `unchanged` variant's
`status` is `unchanged` and its `proof` and `theorem` are the gate's, unchecked. A certifying row
whose caller relies on an [assumed contract](CONTRACT-INTERFACES.md#assumed-contracts) passes with
`status` `verified-assuming` in place of `verified`, and the text output prints an `ASSUMING` line
for it and counts such rows in its summary. When every contract it assumes is of its own
assemblies' methods and other rows prove them, the row is `verified-composed` instead, with a
`COMPOSED` line. The `assumes` array lists those contracts and a production row's `proves`
names the contract it proves of its entry. Both include the audited `closureDigest` and the
`libraryKey` for the library and toolchain used to check it (see
[assumed contracts of the extracted assembly's methods](CONTRACT-INTERFACES.md#assumed-contracts-of-the-extracted-assemblys-methods)).
The JSON document has `schema`, `passed` and `failed` counted over these results, `variants` holding them,
and `requests` as `verify-batch --format json` prints them. The exit code is `0` only when every variant passed.

Read `outcome` on each row in `variants`, `--results` or the merged `--require-results` report
to find what the run established. Use `status` to decide whether the row met its expectation.
For example, a mutation with a checked counterexample has `status` `rejected` and `outcome` `refuted`.

| Outcome | Meaning |
| --- | --- |
| `verified`, `verified-assuming`, `verified-composed` | The proof passed with the contract dependencies described above. Merging groups recomputes local composition. |
| `refuted` | A checked counterexample refutes the production contract for this variant. |
| `unproved` | Proof checking left open goals or an elaboration error. This gives no counterexample. |
| `unsupported` | Metadata or CIL validation refused the extraction, or Lean rejected its extraction certificate. Inspect `failure` for the diagnostic and rerun command. |
| `checked`, `unchanged` | Only compilation or program comparison was required. Neither establishes a proof. |
| `error` | The request, build, environment, audit or comparison failed, or a rejection expectation was not met. Inspect `stage`, `error`, `failure` and any `refutation`. |

### Compare compiled implementations

List each candidate as a variant of the production gate. Set `expect` to `certifies` to prove
the same contract, or to `rejected` with a refutation to check a counterexample. Include memory
preservation and exception behavior in the contract when they matter. A method can return the
right number and still write outside its footprint or throw on a boundary input.

For a successful production proof and each variant checked against that statement, `candidate`
records the extracted `entry`, `assemblySha256`, `identitySha256` and full `profile` from the
checked extraction. The profile includes architecture, word width, byte order and each runtime
capability flag. The row's `profile` string is the catalog label. Use `candidate.profile` to see
the actual assumptions, including those of a custom profile.

A refuted candidate identifies the implementation for which the counterexample was proved.
Independent statements, compilation, program comparisons and failed rows supply no `candidate`.
Compare `outcome`, `statement` and any contract dependencies before using timings to rank
implementations. A proof for one profile makes no claim about another profile.

To share mathematics across builds, put the specification and its lemmas in a package
module that imports neither `Extracted` nor an implementation proof. For example, a lemma
in `ScaleSupport` can prove that adding a word to itself gives twice its natural value
reduced to 64 bits. A multiplication implementation and an addition implementation can
each import that lemma and prove the same method contract for their own `Extracted.program`.
The contract can require a terminating normal return and an empty write footprint. A checked
overflow or a store to caller memory outside that footprint violates it.

In each consumer certificate, `theorem` names the implementation proof. `assemblySha256`
and `identitySha256` identify its compiled inputs. When the proof term refers directly to
theorems in extraction-independent support modules, `supportTheorems` lists each such
`module` and `theorem` with the SHA-256 digests of its compiled `artifacts` (`.olean`
and any `.olean.private` and `.olean.server` parts). An unused import adds no entry.
The list omits indirect references and can be absent. It records references in the proof
term. It does not establish that a lemma was necessary or that two programs are equivalent.
Each implementation needs its own verification. The [local support cache](#local-support-cache)
can reuse the mathematical module when only an implementation changes.

Each successful proof row in `variants` and `--results` records `importAssurance` from the
caller's checked report. A `verified` caller can still depend on a published contract.

| Field | Meaning |
| --- | --- |
| `published` | Identities of the published contracts the caller depends on. Their implementations still require independent verification. |
| `assumed` | Distinct identities of assumed contracts, including interface obligations and assumptions inherited from published contracts. |
| `locallyComposed` | `true` when matching proofs in the results discharge all the caller's local assumptions. The `assumed` list retains their identities. |

Two empty lists mean the proof uses no contract imports. Runtime and initialization premises
still apply. An absent `importAssurance` gives no import information. Check-only, failed,
rejected and unchanged rows omit it. The text summary counts proof rows by category. A caller
that uses a published contract with inherited assumptions appears under both `PUBLISHED` and
`ASSUMING`. See [full verification](FULL_VERIFICATION.md) to recheck imported implementations.

Selection makes no verification claim about omitted variants, and a selection that matches
nothing is an error, except under `--plan`. `--changed` ignores a path under a
`selection.ignore` prefix, and a path under a `selection.all` prefix selects every row. Other
paths select by file kind:

- A `.lean` file selects the variants whose proof or refutation imports it, directly or not.
  A deleted or renamed source under the proof root selects every candidate because its old
  imports cannot be resolved in the current checkout.
- A change to `lakefile.toml`, `lakefile.lean`, `lake-manifest.json` or `lean-toolchain` at
  the proof root selects the proofs in that package, including when the file was deleted.
- A template selects the variants instantiated from it, a profile file the variants extracted
  with it, a catalog or a catalog family's template the gates generated from it, and the
  manifest selects every variant.
- A sidecar or implementation selects the variants that name it or whose extraction imported it,
  including one resolved beside its sidecar or the extracted assembly.
- A file under a project's directory selects every variant built from that project.
  A change to `global.json` or `Directory.Build.rsp` in an ancestor directory also selects
  those variants. Deleting either file can change the compiler or its build options.
- A `.cs` file selects the variants whose extracted reachable methods have PDB sequence points
  in it. A variant with missing debug information, unresolved source paths or referenced
  assemblies is selected. A deleted C# file selects every candidate.
- A `.cs` file that declares a constant, an enum or a parameter default value, which the compiler
  copies into the IL of its users, selects every variant whose extracted assembly sits beside an
  assembly compiled from that file, as the assemblies' portable PDBs record. Matching is textual:
  `const`, `enum`, `DefaultParameterValue`, `DefaultParameterValueAttribute` and assignments
  count even in a comment. An unresolved source path in a neighboring assembly's portable PDB
  also counts as a match.
- An assembly selects the variants extracted from it and those listing it in `references`.
- A `.csproj`, `.props` or `.targets` file selects every candidate regardless of extension casing.

A variant whose program is compared still extracts the variant it compares with, and a variant
whose statement is compared still verifies production for that gate and profile. Even when
only the variant is selected, the production theorem must name the gate's entry method.

### Plan jobs

```text
leancil gates manifest.json --plan 8 --costs earlier/results.json --format json > plan.json
leancil gates manifest.json --plan-group plan.json job-3 --results results/job-3/results.json
leancil gates manifest.json --require-results results --plan plan.json
```

`--plan count` selects rows as a run would, with every selection option, and prints a plan of at
most `count` groups named `job-1` to `job-n`, none of them empty. It verifies nothing. Every row
of one gate and profile is in one group, since its variants need production's extraction and
statement. A changed path outside proofs, templates, catalogs and the manifest still builds and
extracts the candidates to select them by their methods' sources, as in a run. The planner
keeps rows with missing assemblies and extracts the remaining candidates together.

Each gate and profile costs the mean `elapsedSeconds` of its rows in the `--costs` results files,
scaled to the number of its selected rows. Without a record it costs the median of its method's
recorded gates and profiles, else the median of all recorded ones, else 1, so a plan without
costs balances counts of gates and profiles. The planner assigns them largest first, ties broken
by id, each to the group with the least cost, ties broken by group number. The same manifest,
selection and costs give the same plan, and the costliest group exceeds the mean by at most the
cost of one gate and profile.

`--format json` prints an object with `manifest` and `revision`, which every group's results
must carry, `selection` (the selection options, with changed paths relative to the manifest),
`selected` (the row ids in manifest order) and `groups`, each with `id`, `rows` and `cost` in
seconds. The text form prints one group per line. An empty selection plans no group and exits
`0`.

`--plan-group plan.json group` runs the rows of one group, after checking that the plan's
`manifest` is the digest of the current manifest and catalogs; it takes no selection option.
`--require-results directory --plan plan.json` reads every `*.json` file under the directory,
each of which must be a results file. It fails unless each row the plan selected has exactly one
result, with `status` `verified`, `verified-assuming`, `verified-composed`, `rejected` or
`unchanged`, and every file has the plan's `manifest` and `revision`, and prints a `MISSING`,
`DUPLICATE`, `FAILED` or `FOREIGN` line for each row id that breaks a rule. It composes the rows of
all files together, so a callee proved in another group discharges its callers, and prints a
`COMPOSED` or `ASSUMING` line for each row that ends so. A plan with no rows passes.

Add `--format json` to the results check for a single object with a boolean `passed`,
a `problems` array of diagnostic strings and a `results` object in the same format as
`--results`. Check `passed` and the exit code before relying on the report. The merged
`results.rows` follow plan order and carry the verdicts after composition across groups.
The report retains failed rows for diagnosis and omits missing, duplicate and foreign rows.
The results check recomputes `locallyComposed` with the available proofs. A missing callee
leaves its caller conditional even when the saved row reported a successful composition.
The summary counts proofs without `importAssurance` as unknown.

Each group can export and restore [portable support](#portable-support-across-machines) like any
run. Restore only support that a trusted run exported, such as a run of the same repository on a
protected branch, and take its digest from that run's output, never from the downloaded artifact.
The workflow chooses which artifact each job restores.

## Check compilation

`leancil verify-batch requests.json --check` compiles each proof and its import closure against
the selected extraction and reports every request as `Checked` or failed, with source locations
for elaboration errors. Shared support is compiled once where possible, and the compiled
artifacts are private to the invocation. A compile check skips consumer kernel replay and the
theorem axiom audit, removes existing `verified.json` files and issues no certificate: it makes
no trust claim and does not replace verification. A request that expects `rejected` is an error
under `--check`.

## Consumer proof packages

For proofs split across your own Lean modules, pass the Lake package root:

```sh
leancil verify artifacts/Add --proof proofs/Add.lean --proof-root . --theorem MyProof.correctness
```

`artifacts/Add` must be an existing extraction directory. An explicit `--proof` naming a
missing file fails at `proof selection`. If you omit `--proof` or supply a valid proof,
a missing extraction directory fails at `extraction integrity`. In either case `--format json`
prints the failure on stdout without creating a missing extraction directory. If you omit
`--proof` and the extraction is missing, the `rerun` command also omits `--proof`.
When option parsing fails before `verify` reads `verification.json`, the rerun leaves
unspecified proof, root and theorem options implicit so the saved selections still apply.
Explicit selections override saved values even if they follow the rejected option.

The package must meet these requirements:

- It depends on `leancil`, uses the bundled Lean toolchain and has a resolved
  `lake-manifest.json` (run `lake update`). `lakefile.toml` and `lakefile.lean` are both
  supported.
- Its dependencies are resolved git packages pinned to full revisions, in the standard
  `.lake/packages` directory. That directory may be a link to one shared by several packages
  (for example `ln -s ../../.lake/packages .lake/packages`); each dependency must lie inside
  the directory it links to.
- Its CIL sources match the verifier's bundled framework, allowing LF/CRLF differences. A
  mismatch fails and names the revision to pin; [`leancil --version`](CLI.md#version) prints
  the `[[require]]` block that pins it.

Further restrictions are under [limits](#limits).

Verification copies the consumer's Lean sources, Lake configuration and resolved dependency
sources into a temporary package, without trusting the package's compiled caches. It supplies
the selected `Extracted` module before Lake builds the proof and its imports, so shared consumer
modules can themselves import `Extracted`.

The report binds all copied `.lean`, `.toml`, `.json` and `lean-toolchain` files and the
dependency revisions. Sources are checked again before the report is written. New or changed
consumer and dependency modules undergo kernel replay, and the selected theorem's transitive
axioms are audited with the same policy as single-file verification. `verification.json`
records the package root.

## Binding catalogs

```text
leancil bindings catalog.json [--check]
```

A binding catalog generates one proof file per combination of variables from a template, for
gates that share one proof across operations, widths or profiles:

```json
{
  "schema": 1,
  "generatedRoot": "Bindings",
  "families": [{
    "template": "Binding.lean.in",
    "dimensions": [
      [{ "op": "Add", "symbol": "+" }, { "op": "Sub", "symbol": "-" }],
      [{ "width": "32", "type": "uint" }, { "width": "64", "type": "ulong" }],
      [{ "profile": "scalar", "family": "Scalar" }, { "profile": "x64-v3", "family": "Vector" }]
    ],
    "exclude": [{ "op": "Sub", "width": "32" }],
    "rows": [{ "op": "Mul", "symbol": "*", "width": "64", "type": "ulong", "profile": "scalar",
               "family": "Scalar" }],
    "assign": [
      { "match": { "family": "Scalar" }, "set": { "tactic": "decide" } },
      { "match": { "family": "Vector" }, "set": { "tactic": "rfl" } }
    ],
    "gate": {
      "name": "@op@@width@-@profile@",
      "method": "Arithmetic::@op@(@type@,@type@)",
      "profiles": ["@profile@"],
      "proof": "@op@@width@@family@.lean",
      "theorem": "Binding.@op@@width@@family@.correctness"
    },
    "handwritten": [{ "op": "Add", "width": "64", "profile": "scalar", "proof": "AddScalar.lean",
                      "theorem": "Add.correctness" }]
  }]
}
```

The template here would use `@symbol@` and `@tactic@` along with the gate's variables. A family
expands as follows:

- Its rows are the cartesian product of `dimensions`, each a list of variable objects merged left
  to right, without the rows that match an `exclude` object, then the explicit `rows`. A row
  matches an object when it has each of the object's variables with the same value.
- Each `assign` entry, in order, adds its `set` variables to every row that matches its `match`.
- A `handwritten` entry gives variables, a `proof` and a `theorem`. Every row it matches takes
  that proof and theorem and generates no source. An entry that matches no row adds a row of its
  own, which needs the variables of the gate's name, method, profiles and any expected contract.
- Each row yields a gate by recursively expanding each `@NAME@` and `@for NAME [sep "TEXT"]@ ... @end for@`
  block of the `gate` patterns outside `variants` with the row's values and, unless handwritten, a source
  at `proof` with the template's text expanded the same way. Values in `dimensions`, `rows`, and
  `assign[].set` are strings (which may be empty or span lines) or JSON arrays of objects for
  `@for` repetition (including nested arrays); `exclude`, `assign[].match`, and `handwritten` match
  scalar string variables. Standalone `@for` and `@end for@` lines consume their line break; inline
  directives strip nothing.

A variable given twice for one row, by two dimensions or by a row and an assign, is an error, and
so are an `exclude` that matches no row, a row that two handwritten entries match, a placeholder
without a value, a type mismatch between `@NAME@` and `@for NAME@`, an unclosed `@for` or stray
`@end for@`, a cyclic reference, and a variable (at top level or inside a list entry) that no
placeholder (direct or nested) of the template or the gate and no assign's `match` uses. An
`assign` that matches no row prints a `WARNING`. No top-level variable may be named `proof` or
`theorem`. Gate names follow the manifest's rules and must be unique ignoring case. Rows that
generate one path must generate the same text, and generated paths must not differ only in case.

`template`, `generatedRoot` and a handwritten `proof` are relative to the catalog, and a generated
`proof` is relative to `generatedRoot`, which belongs to the catalog alone. Sources are UTF-8
without a byte order mark, with LF line endings, and hold exactly the substituted text.
`leancil bindings catalog.json` writes each source whose bytes differ and prints a `WARNING` for
each `.lean` file under `generatedRoot` that no row produces, which it never deletes. With
`--check` it writes nothing and fails on a missing or differing source and on such a file. An
unknown key is an error.

A [gate manifest](#run-a-proof-catalog) that lists a catalog in `catalogs` writes any missing or
out-of-date catalog sources before it reads any proof source, rejects any stray `.lean` file under
a catalog's `generatedRoot` that no row produces, and verifies each generated gate like a listed
one. Generated sources are ordinary proof sources: they are hashed, elaborated, kernel-replayed
and audited like handwritten files, and generation establishes no theorem. Use the extractor's
[profile templates](PROOFS-BINDING.md#generated-profile-templates) for shared extracted bodies.

### Pin a reviewed contract

To check a generated proof against a separately reviewed specification, add these fields to the
family's `gate` and supply `spec` and `digest` in each row. A gate listed directly in the manifest
can use literal values for both fields.

```json
{
  "expectedContract": { "constant": "@spec@", "sha256": "@digest@" },
  "variants": [
    { "name": "other", "assembly": "alternate/Library.dll", "expect": "certifies" }
  ]
}
```

In a Lean file importing `CIL.Interface.Closure` and the reviewed definitions, run
`#leancil_contract_closure Arithmetic.add` with the fully qualified contract name. Use that name
as `constant` and the lowercase SHA-256 of the UTF-8 bytes of the decoded `canonical` JSON string
as `sha256`, with no trailing newline. Review changes to that digest separately from the proof.
The [canonical closure](CONTRACT-INTERFACES.md#sidecar-schema-1) covers the definition and the
consumer definitions it depends on. It references CIL and toolchain declarations by name.

Production must state the named method or outcome contract's `Holds` directly on
`Extracted.program` at index zero. The audit compares the closure in the replayed proof environment
before writing a certificate. A certifying variant proves the same statement and a rejected
variant refutes it, each with the same closure. A pinned gate disallows `statement: independent`.
An `unchanged` variant only compares programs. Compile-only checks make no contract claim.

A mismatch fails the affected row and identifies its gate, profile and variant. A passing proof
row records `expectedContract` in the results and in the certificate's `statementIdentity` when
it has a certificate. When collecting jobs, `--require-results` checks the recorded pin too.

### Require a reachable outcome

A proof of `Holds` can succeed if no input satisfies the precondition. To require an
admissible execution as well, include a second theorem in the proof and name it in the pin.
For example, a catalog can request a return from its reviewed method.

```json
{
  "expectedContract": {
    "constant": "@spec@",
    "sha256": "@digest@",
    "witness": { "kind": "method-return", "theorem": "@name@.exampleCall" }
  }
}
```

The witness theorem must state the indicated predicate directly on the named contract,
`Extracted.program` and method zero. Use the same proof package as the correctness theorem.

| Kind | Predicate | Evidence to supply alongside the correctness theorem |
| --- | --- | --- |
| `method-return` | `MethodContract.HasReturn` | A permitted call |
| `outcome-return` | `OutcomeContract.HasReturn` | A permitted call whose `raises` is `none` |
| `outcome-exception` | `OutcomeContract.HasException` | A permitted call selecting a particular exception |

For a two-word addition with an unrestricted precondition, a proof of
`Arithmetic.add.HasReturn Extracted.program 0` can use
`Arithmetic.correctness.hasReturn (0, 1) Memory.empty_wellFormed rfl trivial`.
Supply the input, well-formedness of the initial memory, agreement of the arguments with the
entry signature and the precondition proof. The outcome helpers `hasReturn` and `hasException`
also take the equation selecting that outcome. The proof establishes the actual checked return
within the footprint and postcondition, or the declared exception.

Witnesses cover static methods with zero or more signed or unsigned 32-bit or 64-bit integer
arguments. They concern the selected profile in the checked model. The certificate's runtime
and initialization assumptions still apply. Calls under imported or assumed contracts are
unsupported. A missing, mismatched or unproved witness fails verification when requested.
Each certifying variant needs its own evidence. Refutations and program comparisons make
no claim about reaching the specified outcome.

The certificate's `statementIdentity.nonVacuity` and the result row's `nonVacuity` record
the witness theorem, kind and audited axioms. Their absence gives no evidence of a feasible
call. The scope is `oneModelExecution` and `domainCoverage` stays `notChecked`. Review which
inputs the precondition excludes and whether all intended outcomes are covered separately.

## C# source diagnostics

C# projects built with the pinned .NET 11 SDK can opt into Roslyn warnings for methods
they intend to verify. Build the analyzer from the root of your LeanCIL checkout.

```sh
dotnet build SourceDiagnostics -c Release
```

Add the following to the consumer project. Adjust the path to your LeanCIL checkout.
This works with both [a single project proof](#run-a-project-proof) and
[`LeanCILProof` items](#project-proof-items). Build the analyzer before running
`leancil gates` on each machine, including in CI. Rebuild it after each update of
the LeanCIL checkout. MSBuild uses the DLL at the given path without checking its age.

```xml
<ItemGroup>
  <AdditionalFiles Include="LeanCIL.methods.txt" />
  <Analyzer Include="../LeanCIL/SourceDiagnostics/bin/Nethermind.LeanCIL.SourceDiagnostics.dll" />
</ItemGroup>
```

Put one case-sensitive XML documentation ID per line in `LeanCIL.methods.txt` next to
your project file. Include the `M:` prefix. A constructor uses `#ctor`. This example
selects two overloads of `Rate` in `Example.Quote`.

```text
M:Example.Quote.Rate(System.Int32)
M:Example.Quote.Rate(System.Int64)
```

Run `dotnet build` with the same configuration and target framework you intend to extract.
The analyzer adds no runtime dependency or verification attributes. Editors using the same
SDK compiler and analyzer configuration can display the warnings on the same source spans.

The compiler reports a missing analyzer DLL as error `CS0006`. To also fail the build on
boxing in a selected method (`LCIL0001`), an analyzer load warning (`CS8034`) or an
analyzer exception (`AD0001`), add this optional group to the consumer project.

```xml
<PropertyGroup>
  <WarningsAsErrors>$(WarningsAsErrors);LCIL0001;CS8034;AD0001</WarningsAsErrors>
</PropertyGroup>
```

These settings apply to ordinary builds and the private build that `leancil gates`
runs before extraction. `CS8034` and `AD0001` apply to every analyzer in the project.

For projects built separately from `leancil gates`, MSBuild can build the analyzer alongside
the consumer. Keep `AdditionalFiles` and replace the `Analyzer` item with this project reference.
Direct project gates reject all `ProjectReference` items, including analyzer references.
Keep both framework settings on this reference so the analyzer builds for the .NET 11 compiler
host even when the consumer selects an earlier runtime with `dotnet build -f`.

```xml
<ProjectReference Include="../LeanCIL/SourceDiagnostics/Nethermind.LeanCIL.SourceDiagnostics.csproj"
                  OutputItemType="Analyzer" ReferenceOutputAssembly="false"
                  SkipGetTargetFrameworkProperties="true"
                  GlobalPropertiesToRemove="TargetFramework" />
```

The analyzer targets the .NET 11 compiler host. Hosts running on .NET Framework cannot load it.
The analyzer skips generated code and methods without a matching ID. An empty list disables analysis.
Conditional compilation determines which expressions the analyzer sees.

| Warning | Source location | Suggested action |
| --- | --- | --- |
| `LCIL0001` | Boxing conversion | Keep the value in its concrete type. |
| `LCIL0002` | `=>` in a capturing lambda or `delegate` in a capturing anonymous method | Pass state explicitly. |
| `LCIL0003` | `when` in a catch filter | Keep the filter outside the method being verified. |

These warnings predict possible extraction problems. The compiler may optimize away a
conversion. The analyzer checks lambdas and anonymous methods for captured variables.
If an inner function captures a parameter of its enclosing function, only the inner
function gets a warning for that capture. The capture check skips local functions and
can miss indirect captures through them.
A clean build gives no assurance about the emitted CIL or a proof. Run
[`leancil extract`](CLI.md#extract) on the built assembly to check the actual instructions,
then verify the proof for that extraction.

### Matching warnings to compiled methods

Each warning carries the selected method's XML ID in `Diagnostic.Properties["documentationId"]`,
including warnings inside nested functions. The SDK's default `ErrorLog` format records this
value under `properties.customProperties.documentationId` on each result.

1. Capture the diagnostics and DLL from the same fresh build. Keep each configuration and
   target framework separate. A documentation ID identifies a declaration across builds,
   so it cannot establish that a saved diagnostic log belongs to a particular DLL.
2. Run [`leancil blockers`](CLI.md#report-extraction-blockers) on that DLL with the intended
   method selectors and profiles. Check `assemblySha256`, `mvid` and `extractorSha256` against
   the build and tool you used. A PDB is optional. Admission requires a .NET 11 Release
   assembly. Debug builds can produce warnings but their entries are `notChecked`.
3. Match `documentationId` exactly on `admitted` or `blocked` entries. Keep each MethodDef
   token (`methodToken`), ordered `typeArguments` and `profileSha256` separate. Generic
   specializations share the definition's ID and token. The report's `resolvedProfiles`
   maps each digest to the full profile as recorded in an extraction. The digest covers
   the result of `JsonSerializer.SerializeToUtf8Bytes(profile)` with default settings and
   the original field order, including the resolved flags for an `@file`.

An ambiguous or unsupported XML ID is `null`, for example when two methods differ only
in return type, the calling convention is vararg, or a lambda has no source declaration. Leave those entries
unmatched. All three identity fields are `null` for `notChecked`. Discard a match if
the diagnostic log's origin is uncertain or the assembly, tool, selected arguments,
profile, references, imports or assumptions change. Rerun admission for the new inputs.
Only verification checks a proof.

## Proof-authoring workspace

`leancil workspace` generates one method's extraction into the proof's Lake package so the proof
file shows live goals in the editor; `leancil watch` keeps it current. The synopses and options
of both are in the [CLI reference](CLI.md#editor-workspace).

```sh
leancil workspace path/to/Library.dll 'Type::Method(parameter-types)' --profile arm64-advsimd --proof proofs/Method.lean --theorem MyProof.correctness --proof-root .
```

Use the exact assembly and method selector of the consumer build. Run `lake update` in the
package first; the pinned Git dependency and framework/toolchain checks of
[consumer verification](#consumer-proof-packages) apply.

### Editor extraction modules

Each selected method and profile gets its own module, so proofs of different methods share a
package and stay open at once. The command prints the import:

```text
Editor extraction: Workspace.Wide::get_IsZeroOrOne() (scalar)
  Import: import Extracted.Wide_get_IsZeroOrOne_1f0c2a9e, import ExtractedSymbols.Wide_get_IsZeroOrOne_1f0c2a9e
```

The module is `Extracted.KEY`, with `ExtractedSymbols.KEY` for PDB names; `ExtractedSymbols.KEY`
exists only while the assembly has a matching portable PDB. KEY is the method's type and name
followed by the first eight hex digits of the SHA-256 of the assembly's simple name, the method's
full signature, the profile name and the initialization assumptions. A rebuild or an assembly
version change therefore keeps the key, and overloads and profiles of one method get different
keys.

The declarations keep the `Extracted` and `ExtractedSymbols` namespaces, so a proof names
`Extracted.program` whichever key it imports. No plain `Extracted` module is generated: a proof
that names no method fails at its import instead of checking against whichever method was
selected last. The command warns when the proof imports plain `Extracted` or another method's
key and names the import to use. `leancil new-proof` writes the keyed import, so a generated
outline resolves in the editor without editing.

The command writes under the package's ignored `.lake` directory and leaves the manifest and
the pinned checkout untouched:

| Path | Contents |
| --- | --- |
| `.lake/leancil` | The sources of the editor library `LeanCILEditor`, `Extracted/KEY.lean` and `ExtractedSymbols/KEY.lean`. `selections/KEY/selection.json` there records the selection and its proofs. |
| `.lake/package-overrides.json` | Written in a package that pins `leancil`. Lake applies it over the manifest, so the `leancil` requirement resolves to `.lake/leancil-framework`. |
| `.lake/leancil-framework` | The framework package for a generated or pinned consumer. Its source and build directories point into the certified [library cache](CLI.md#library-cache). |
| `.lake/leancil-editor` | The editor package for a pinned consumer or a LeanCIL checkout. In a checkout, this package has its own `.lake/leancil-framework` requirement. |

Lake builds the generated modules and rebuilds helpers that import an extraction when it
changes. Other methods' modules stay as they are. A generated or pinned consumer compiles no
framework module and holds no framework build.

In a LeanCIL checkout, run the language server from `.lake/leancil-editor` to use the cached
framework. From the checkout root, check a proof in this package with
`lake -d .lake/leancil-editor lean /absolute/path/to/Proof.lean`. Lake commands in the root
package itself build the checkout's own framework.

`workspace` and `watch` compare the checkout's `CIL` and `StrictBinding` sources with
the tool's library inputs. A match lets Lake read the certified library by path and compile
only the extraction modules. When a source differs,
`workspace` names it and Lake builds the framework in the checkout's `.lake/build`. After
reverting the edit, run `workspace` again or keep `watch` running to return to the cache.
When the framework changes, Lake checks all recorded extractions for a rebuild, even if the
assembly did not change.
Use the same Lean toolchain, framework options and dependency manifest as the tool. The editor
package rejects configuration changes that could produce incompatible files in `.lake/build`.

The first `workspace` that needs a missing certified library builds it whole, as
`verify --proof-root` would. `workspace` caches the library in CI too, where `verify` bypasses
the cache, because the package must require a library that stays on disk.

Building in the package, `lake env lean` and the language server leave an up-to-date library
unwritten. `workspace` and `watch` fail if their build changed any library file, and the next
run replaces a cache entry that no longer matches its manifest. A tool with different framework
sources has a library under another cache key. The next `workspace` or `watch` updates the
framework package to point to the matching library.

[`leancil workspace --remove`](CLI.md#editor-workspace) drops one method's selection.

The command rejects:

- a package that already has overrides it did not write;
- consumer sources named `Extracted.lean` or `ExtractedSymbols.lean`, or inside an `Extracted`
  or `ExtractedSymbols` directory, because they would shadow an extraction. The output directory of
  `leancil extract` holds such a file: keep it outside the proof package;
- a proof root with no lakefile, or with no `lake-manifest.json` because `lake update` has not
  run there. The message gives the cause and the fix.

The editing loop is:

1. Open the proof in the editor and edit it in place.
2. After changing and rebuilding the C# assembly, run the same `leancil workspace`
   command, or keep `leancil watch` running. Either regenerates the extraction in
   place; an unchanged method changes no file and rebuilds nothing.
3. Restart the file in the editor (Lean 4: Restart File) to load the new
   extraction. From a terminal, `lake lean proofs/Method.lean` checks the proof
   the way the language server does.

### Watch

```sh
leancil watch . --project src/Library/Library.csproj
```

`leancil watch` checks the contents of C# and MSBuild files, recorded selections, assemblies,
PDBs, profile files, adjacent contract files, the tool, and the package sources and configuration.
It waits for edits to settle before starting a cycle. If the tool changes or becomes
unavailable, the watcher clears its saved results and certificates and exits. Restart
`leancil watch` with the installed tool.

1. Watch runs `dotnet build` when a project input changes or a previous build failed.
2. It checks each extraction and rebuilds changed editor modules and missing editor outputs.
3. It verifies proofs whose extraction, imported package sources or Lake configuration changed.
   Each proof has a separate directory under `selections/KEY/proofs/`. The verifier checks a
   private copy of the generated sources and a manifest relative to that directory. The
   editable modules never supply verification inputs.

If a compiled editor import (`.olean`) or reference index (`.ilean`) is missing, the
next cycle asks Lake to rebuild that module and lists it in `refreshed`. This repair
leaves current proof results and certificates intact. Deleting an output alone does
not start a cycle. Run `watch --once` to repair it or wait for the next watched edit.

For each `--project`, watch checks the project's `.csproj.user` file and three groups
of build inputs.

- Under the project directory it checks `.cs`, `.csproj`, `.props` and `.targets` files regardless
  of extension casing. It also checks `.editorconfig`, `.globalconfig` and the source analyzer's
  [`LeanCIL.methods.txt` selection](#c-source-diagnostics). It skips directories named
  `bin`, `obj`, `.git`, `.lake` and `.vs`.
- In the project directory and each ancestor up to the filesystem root it checks
  `global.json`, `Directory.Build.props`, `Directory.Build.targets`, `Directory.Build.rsp`
  and `Directory.Packages.props`.
- In the same directories it checks `NuGet.Config`, `NuGet.config`, `nuget.config`,
  `.editorconfig` and `.globalconfig`.

Adding, deleting or changing a candidate triggers a rebuild even when a nearer file
takes precedence. Replacing a file with identical contents leaves the build current.
Watch does not follow arbitrary imports or linked files outside the project tree.
Restart it after changes to untracked inputs such as resources, other `AdditionalFiles`,
analyzer assemblies, `packages.lock.json`, generated imports in `obj`, SDK installations,
user-level restore settings or build environment variables.

For each project, the JSON `build` array reports each distinct located error with its full
source path, starting line and column, code and message. If a project fails without a located
error, watch reports `MSB` against its project file with line and column zero.

A live watcher retains one extraction per selection within a 32 MiB budget for source,
symbol and manifest text. A proof save can reuse it when the assembly and PDB hashes,
selector, runtime profile, initialization assumptions, tool and toolchain still match.
An adjacent contract file disables this reuse. The workspace accepts no explicit references,
imports or external effects. Restarting the watcher or using `--once` prepares selections afresh.

After an assembly edit, watch can also skip generating an extraction for an unchanged
straight-line integer method in a fieldless static class under the built-in scalar profile.
It resolves and validates the method again and compares the body bytes, metadata, signature,
owner, token and editor symbols. This shortcut requires unchanged proofs. A later proof edit
needs an extraction bound to the current assembly. Other methods get a fresh extraction after
a rebuild that changes the assembly or PDB.

In a pinned consumer package, watch checks up to two distinct proofs per session with one
worker. They share source and support preparation. Each keeps its theorem environment,
extraction checks, kernel replay, audit and certificate. Live progress on standard error
includes preparation counts and provisional proof outcomes. Use the completed cycle on
standard output for the result after the final input check. With `--format json`, each
cycle occupies one JSON line.

In a LeanCIL checkout, `watch` verifies a named theorem as a single-file proof against the
tool's bundled framework. The proof can import its keyed extraction and symbols, the framework
and Lean's standard libraries. Put helper declarations in the same file or use a consumer
package with a pinned `leancil` dependency for proofs that import other project modules.

While framework sources differ, the editor uses the local build and `watch` reports a named
theorem as `failed` with the changed file. Restore the matching sources or rebuild the tool
from the checkout before verifying again. A selection without `--theorem` still refreshes
its editor modules and reports `unverified`.

If the package configuration is invalid, `watch` clears the recorded proofs' cached results
and certificates. After you restore the configuration, `watch` checks those proofs again.

With `--goals`, each verification runs as
[`verify --goals`](CLI.md#goals-of-an-unfinished-proof) and `watch` prints, under each proof,
the goal at every `sorry`, before every failing tactic and left unsolved. The goals of a proof
whose inputs did not change are printed again from its last run. Each result's `goals` holds
them in the JSON line; without `--goals` it is `null`.

For a failed verification, `report.failures` contains the diagnostics. On later cycles
with the same failure, `rechecked` is false, `report` is null and `cachedFailures`
contains those diagnostics in the same order. Each goal's `diagnostics` indexes the
applicable array. Text output repeats the locations and first lines of unchanged errors.
Moving the package or assembly invalidates a failed result. If a goal or error names a
CIL position, watch also rechecks the failed proof when the DLL or portable PDB changes.
The PDB document table can affect navigation even when sequence points stay the same.

Each proof gets one status per cycle:

| Status | Meaning |
| --- | --- |
| `verified` | Ordinary verification passed. |
| `failed` | Verification failed. The verify report locates each error in the Lean source and, for a stepping tactic, the C# line. |
| `stale` | The C# build failed or inputs changed during the cycle. Watch clears the proofs' certificates and cached results. |
| `missing` | The method no longer extracts (deleted or renamed). Its editor modules are removed, so the proof fails at its import. |
| `unverified` | The selection names no `--theorem`; only the editor modules were refreshed. |

A `missing` selection stays recorded until the method returns or its directory is deleted.
When an edit interrupts verification, the active session finishes. Watch discards the
cycle's results, skips pending sessions and retries once the inputs settle. With `--once`,
a stale cycle exits with status 1.
Replacing a selected DLL or PDB after a successful build triggers a refresh without
rebuilding the project. Watch compares the contents of these files even if their sizes
and timestamps are unchanged. Keep generated C# sources under `obj` or `bin` so the
build's own writes do not trigger another build.

After a failed build, `watch` waits for the next input change. Even a proof save in a
separate directory retries the project build. Every proof stays `stale` until all projects
build successfully, then `watch` verifies them again. Later proof-only edits in that
directory skip the C# build, including edits that fix a failed proof.

A result whose inputs did not change has `rechecked` false. Its `verified.json` still names
the assembly that the verifier checked. Watch rechecks the proof if the certificate,
manifest or private extraction source changes or disappears.

See [watch measurements](performance/Watch.md) for a reproducible two-method workload.

A proof with no `lakefile.toml` or `lakefile.lean` in its directory or above it needs no setup.
The command makes that directory a Lake package: it writes a `lakefile.toml` that declares the
editor library and a `lean-toolchain` beside the proof, and runs `lake update` without network
access. The package requires `leancil` by `path` from `.lake/leancil-framework`, so it holds no
framework sources or build. The command creates no Git repository or commit. Verification
accepts only dependencies pinned by a Git revision, so pass such a proof to ordinary
`leancil verify <extraction> --proof <file>` without `--proof-root`; `watch` does that for such
a package.

The workspace command certifies nothing: it writes no `verified.json`, trusted support manifest
or verification receipt. Run ordinary verification on the same files:

```sh
leancil extract path/to/Library.dll 'Type::Method(parameter-types)' artifacts/Method arm64-advsimd
leancil verify artifacts/Method --proof proofs/Method.lean --proof-root . --theorem MyProof.correctness --fresh
```

Verification never reads the editor library. Its fresh source package skips `.lake`, takes
`Extracted` from the extraction it checks, and builds on a certified library whose lakefile
does not declare `LeanCILEditor`. For each `Extracted.KEY` or `ExtractedSymbols.KEY` the
proof's closure imports, it generates a module containing only `import Extracted` (or
`import ExtractedSymbols`), after checking that KEY is the key of the extraction it checks; a
key of another extraction is rejected. The theorem and certificate audits read `Extracted`
itself, with extraction identity checks and independent kernel replay. A forged or stale editor
module therefore changes nothing verification reads, and a certificate depends on the pinned
`leancil` revision.

## Compiled library identity

The whole-library cache key covers the framework sources and build configuration, the
runtime identifier, the Lean compiler and checker binaries, and the cache format. Independent
builds can have the same key and different compiled bytes. For example, a module may record
the absolute path of its source in a temporary build directory. A generated binder name can
also depend on which command first requests an equation. Canonical fingerprints omit stored
linter diagnostics but retain declaration names, binder names and proof terms.

Keep each build with its own `cache-manifest.json` and the trusted digest or local receipt
for that manifest. A different build's digest cannot authenticate changed files, even if
only a directory name changed and the file sizes match. Restore a complete build instead
of copying individual modules between caches. A byte difference alone does not show that
the declarations or their proofs changed.

## Local support cache

Successful runs locally certify extraction-independent support artifacts for reuse across
method gates. A support generation is keyed by:

- the effective Lake configuration files, ordered resolved import paths and dependency revisions;
- the `lean`, `leanchecker` and `lake` binaries, the certified framework's source identity
  and compiled module hashes, and the verifier;
- the environment variables Lean, Lake and elan read: `LEAN_*` except
  `LEAN_NUM_THREADS`, `LAKE_*`, `ELAN_*` and `RESERVOIR_*`. Unrelated variables
  such as `DOTNET_HOST_PATH` do not affect reuse. If consumer elaborators read
  other variables, list them in `LEANCIL_CACHE_ENVIRONMENT` (comma-separated).

A later run restores support per module:

- Each generation records every module's source, compiled-import and artifact hashes. A later
  run restores the largest import-closed set of modules whose sources are unchanged, so editing
  one helper or adding unrelated proof files keeps the rest.
- Each restore uses files from one authenticated generation. If copying fails, the verifier
  discards the incomplete copy before trying another generation. Failed collection also
  removes the private staging directory when the filesystem permits it.
- Modules that transitively depend on `Extracted` (but not on the extraction certificate audit
  or a proof module) are also bound to the generated `Extracted.lean` text. That text carries
  no assembly hash, so an assembly change outside the extracted program keeps it
  byte-identical. Restoring these modules skips their rebuild but never their kernel replay
  against the freshly built `Extracted`. The certificate binds the actual assembly through the
  extraction integrity check and `assemblySha256` in the report.
- Lake decides reuse from its own traces; if it rebuilds any restored extraction-independent
  module, every module is replayed again.
- An unchanged proof may reuse its authenticated successful result only for the same
  extraction identity, theorem and inputs; extraction integrity is checked again.

Reuse is authenticated and local to the machine:

- A rebuilt framework with different compiled bytes cannot restore support from the previous
  build, even when its sources are identical. This rule covers generated extraction certificates,
  whose Lake traces depend on those compiled imports.
- Modified or unsigned cache files fall back to rebuilding and kernel replay, and a corrupt
  entry is replaced.
- Concurrent verifiers publish through an atomic rename. On Windows, publication retries for
  up to one second when a reader blocks the rename. Republishing the same module set is a no-op.
- [`--fresh`](CLI.md#verify) disables both consumer caches.
- On another machine, `LEANCIL_CERTIFIED_LIBRARY` can supply a prepared base library, or
  `LEANCIL_CERTIFIED_LIBRARY_DESCRIPTOR` can point at a pinned release descriptor file or
  directory so `leancil` downloads and replays the certified library for the current runtime
  instead of building cold; see [library cache](CLI.md#library-cache).

Entries are stored in `success-v1` under the [library cache](CLI.md#library-cache) directory:

- Generations hard-link files whose bytes an earlier generation holds, so a new generation
  costs about its changed modules. Each entry is authenticated on its own, and in-place damage
  to a shared file rejects every entry holding it.
- A generation not restored or republished for `LEANCIL_SUPPORT_RETENTION_DAYS` (default 7) is
  evicted when a later one is published, together with staging directories left by killed runs.
- A cache that cannot be written, for example on a full disk, prints a warning with its
  location and free space; the verification result stands.

## Replay

Kernel replay and the theorem audit run the pinned toolchain's `leanchecker` and the library's
`leancil-audit` directly, with the `LEAN_PATH` that `lake env` resolves after the build and
`LEAN_SYSROOT` set to that toolchain. The audit reads
the replayed oleans and elaborates no consumer source. The resolved import paths are compared
with those resolved before the build.

## Batch verification

```text
leancil verify-batch requests.json [--check] [--fresh] [--rebuild-library] [--trace] [--dependencies]
    [--parallel count] [--results results.json] [--format text|json]
```

`leancil verify-batch` verifies many requests against one consumer snapshot in one session:

```json
{
  "schema": 1,
  "proofRoot": ".",
  "requests": [
    { "output": "artifacts/Add", "proof": "proofs/Add.lean", "theorem": "MyProof.correctness" },
    { "output": "artifacts/Mutant", "proof": "proofs/Refutation.lean", "theorem": "Mutant.refuted",
      "expect": "rejected", "refutes": 0 }
  ]
}
```

Paths are relative to the manifest. Each `output` is an extraction directory written by
`leancil extract` and must lie outside the consumer sources (for example under `artifacts/`).
A request's optional `expect` is `verified` (the default) or `rejected`; a `rejected` request
names in `refutes` the index, from 0, of a `verified` request of the same manifest. Unknown manifest
properties are rejected. `verify-batch` uses existing extractions. An assembly change or
missing extraction directory fails at `extraction integrity` as a stale input. If proof selection
fails first, the report retains that failure. The command leaves missing output directories
absent and reports the other requests independently.

| Option | Meaning |
| --- | --- |
| `--check` | [Compile only](#check-compilation); no certificate. |
| `--fresh`, `--rebuild-library` | As for [`verify`](CLI.md#verify). |
| `--trace` | Trace every request's proof; see [trace the proof's steps](CLI.md#trace-the-proofs-steps). |
| `--dependencies` | Print each verified request's [proof dependencies](CLI.md#proof-dependencies) after the per-request results or include its full input map in JSON. Incompatible with `--check`. |
| `--parallel count` | How many workspaces after the first run at once. The default is processor count / 8, at least 1. |
| `--results results.json` | Write every outcome as JSON, in request order. |
| `--format json` | Print one JSON document instead of the per-request lines; see [batches](CLI.md#batches). |

Each request prints `PASS verified`, `PASS rejected` or `FAIL` with its stage and diagnostics
as soon as its outcome is final (an unchanged-result cache hit, or the end of its workspace),
so lines follow completion order. The exit code is `0` only when every request met its
expectation.

- Only the last request for an output writes its `verification.json` and determines which of
  `verified.json` and `failed.json` remain. Paths to the same directory count as one output,
  including paths with a trailing separator. A failed selection removes a stale certificate.
- Each `--results` entry has `output`, `proof`, `theorem`, `expect`, `status`, `stage`, `error`,
  `axioms`, `libraryBuild`, `failure` and `elapsedSeconds`. `failure`, and the `failed.json` of
  each failed or rejected output, hold the report described in
  [failure reports](CLI.md#failure-reports). In `verify --proof-root`, `verify-batch` and `gates`,
  a missing proof such as `Proofs/Absent.lean` still identifies the requested module
  `Proofs.Absent`. If the path does not name a `.lean` file under the proof root, `module` is
  `null`. The report keeps the original failure stage and message.
- `elapsedSeconds` is the time from the start of batch verification until that request's result
  is known, including shared preparation and waiting for earlier workspaces and excluding later
  workspace cleanup. Requests that share work can finish together, so do not sum these times as
  independent costs. Normal verification and compile checks report the same measure.

A request with `"expect": "rejected"` must prove a counterexample to the contract of the
positive request identified by `refutes`. The kernel checks the refutation theorem for the
rejected request's extracted method. The verifier matches `MethodContract.Refuted`,
`OutcomeContract.Refuted` or `OutcomeContract.RefutedCLR` to the corresponding positive
contract. An unsupported operation leaves a CLR contract inconclusive. The positive request
runs first in the same session. The rejected request prints `PASS rejected` with the refuted contract and method signature. A failed
extraction, a proof that does not build, a refutation of another contract, a theorem that states
no counterexample predicate or a target that did not verify fails it, and the `FAIL` line ends
with `no verified refutation of request N`. A failed refutation removes its `verified.json` and
writes `failed.json`.

The session takes one source snapshot, restores certified support once and checks each
extraction's integrity. Requests share work as follows:

- The verifier compares the source hashes from each fresh snapshot to check the pinned LeanCIL
  framework. When the bytes differ, it checks the decoded text with normalized line endings.
- To find keyed extraction imports and symbol dependencies, the verifier indexes the source
  paths in the snapshot. It reads imports once per reached file and follows every matching
  path when several package roots provide the same module.
- Requests whose `Extracted.lean` is identical share one Lake workspace: one `lake build` of all
  their proof modules, one extraction certificate audit and one kernel replay of the union of
  non-certified modules. Requests with different extractions use separate workspaces.
- The first workspace certifies the extraction-independent support, and later workspaces reuse
  exactly those artifacts.
- Each request keeps an independent certificate. It is audited in its own Lean process importing
  only its own proof module, and it fails only for build or replay failures in its own import
  closure or in the shared extraction certificate.
- With `LEANCIL_EXPORT_CONSUMER_SUPPORT` set, a batch writes one
  [portable support](#portable-support-across-machines) manifest: the union of the
  extraction-independent support of every workspace that passed replay, audits and stability
  checks. A module whose bytes differ between workspaces is left out, together with its
  importers.

Related multi-method extractions reuse identical generated method evidence within a batch. The
verifier picks a first workspace containing the largest common source body and factors its
shared profile/layout header and method declarations into modules named by their content
hashes. Unique wrappers stay in `Extracted`; a single extraction, or a group without shared
method evidence, is compiled as extracted.

- The regenerated source hash is checked before factoring. Component identities include their
  exact sources and imported component identities; the authenticated
  [support cache](#local-support-cache) also binds the framework, toolchain, verifier policy and
  source/import closure.
- Later workspaces copy only components whose complete source dependency closure matches.
  Changed artifact bytes prevent replay reuse.
- Call connections, constrained calls, the complete translation certificate, the compiled axiom
  audit and the final input checks run for every extraction.
- Only components of the first workspace are shared, and method indices are not renamed to
  find structurally equivalent methods, so unrelated groups can repeat evidence. Generated
  components are not exported as portable support.

If a proof build changes an extraction's compiled module, verification fails at
`extraction integrity` and issues no certificate for that request. The diagnostic names each
changed module part with its before/after SHA-256 hashes, whether preparation restored or built
the certificate, the isolated package path, and artifact/trace modification times and trace
hashes. It compares Lake's `depHash` and the import hashes recorded in the two module traces.
The first changed direct import takes priority over a changed transitive import group.
For example, `CIL.Runtime.ProgramEntry:importAllArts` identifies that module's import artifacts,
while `CIL.Runtime.ProgramEntry transitive imports (legacy)` covers its dependencies.
An unchanged import list can accompany a new `depHash` when another build input changes.
Import details can be unavailable for missing, malformed or large traces (over 1 MiB).
These values help investigate a rebuild. Only the compiled part hashes decide this integrity check.

## Portable support across machines

A trusted producer can export the extraction-independent support it certified so that another
machine skips its kernel replay. The producer prints the manifest path and SHA256 digest to
standard output in text mode. With `--format json` it prints both to standard error and
writes only the JSON report to standard output.

| Variable | Set on | Meaning |
| --- | --- | --- |
| `LEANCIL_EXPORT_CONSUMER_SUPPORT` | producer | Output directory for the manifest `<digest>.json` and its artifacts `<digest>.files/`. |
| `LEANCIL_DISABLE_SUCCESS_CACHE=true` | producer | Disable local receipts; a supplied portable manifest stays in use. |
| `LEANCIL_CONSUMER_SUPPORT` | receiver | Manifest path, or several separated by the platform path separator. |
| `LEANCIL_CONSUMER_SUPPORT_SHA256` | receiver | The independently trusted digest of each manifest, comma-separated in the same order. |
| `LEANCIL_RESTORE_CONSUMER_SUPPORT=true` | receiver | Copy the manifest's compiled artifacts before building, so Lake reuses them instead of rebuilding. |
| `LEANCIL_CACHE_ENVIRONMENT` | both | Extra variables that elaborators read, bound into the cache keys. |

- A successful consumer verification writes the export and prints its SHA-256. In GitHub
  Actions it also writes the `consumer-support-sha256` step output.
- Set `LEANCIL_DISABLE_SUCCESS_CACHE=true` when a new export is required, since an unchanged
  whole-proof cache hit skips publication.
- Take each trusted digest from an independent source, for example a producer job output. Never
  derive it from an untrusted download.

No local receipt secret is exported. Each manifest is authenticated by its own digest: a missing
or incorrect trusted digest fails verification, and an incompatible manifest (another schema,
verifier policy, library, source snapshot or toolchain) falls back to replay. Reports record
`consumerSupportSha256` when portable support was used. `--fresh` bypasses portable reuse.

The receiver builds fresh sources. It skips kernel replay only when the verifier, certified
framework, installed Lean artifacts, normalized source snapshot, pinned dependencies and
**entire compiled support import closure** match the producer.

- Fingerprints use the pinned Lean serializer on all compiled module parts, excluding only
  `Lean.Linter.lintLogExt`: persisted linter diagnostics include temporary absolute source
  filenames. All declarations, imports and other extensions are covered, including source paths
  stored in semantic values.
- The compiled files are never rewritten, and their raw hashes must stay stable throughout
  verification. Environment differences are allowed only if the fingerprints match.
- A changed dependency invalidates every dependent module, even when a referencing theorem's own
  bytes are unchanged.
- Extraction-dependent modules and the public proof are always checked.

A manifest names each module's compiled artifacts and their hashes, plus a digest of the Lean,
Lake and checker binaries and of the variables bound into
[local cache keys](#local-support-cache); values are never written. With
`LEANCIL_RESTORE_CONSUMER_SUPPORT=true`, a receiver whose binaries and bound variables match
copies those artifacts before building.

- Each restored file must match its manifest hash, or verification fails. A manifest without its
  files falls back to a fresh build.
- Restored bytes are the producer's, as with local receipts: an elaborator that reads the source
  path or an undeclared variable keeps the producer's result. Declare such variables in
  `LEANCIL_CACHE_ENVIRONMENT`.
- Replay is skipped only for modules whose bytes match a manifest fingerprint.

`scripts/PrepareLibrary.cs` records canonical framework fingerprints inside the certified
library. Its independently trusted manifest digest covers this table along with the library
sources and artifacts. A receiver reuses entries only for the same module name, exact
compiled-part presence and hashes, and matching normalization version, Lean executable and
native auditor bytes, toolchain release and runtime identifier. Relocating unchanged artifacts
does not invalidate them. Changed modules and tools fall back to normalization; changed
authenticated table bytes fail verification. This reuse of a pure byte transformation also
applies when local receipts are disabled or `--fresh` uses a supplied certified library. It does
not change portable support eligibility, source/import checks, theorem audits or kernel replay.

## Replay profiling

Set `LEANCIL_PROFILE_CONSUMER_REPLAY=true` with `LEANCIL_TRACE_DIRECTORY` to record JSON
timings for each replayed module. This diagnostic mode runs the pinned toolchain's
`LeanChecker.replayFromImports` serially, including each module's import loading, to isolate
each module's cost; it does not predict normal parallel checker throughput. Normal consumer
replay runs the same routine in parallel and records timings too. Both modes replay the exact
resolved module list and keep the final theorem/axiom audit and source/artifact stability
checks. Replay passes `LEAN_NUM_THREADS` to the Lean frontend (default two) to bound concurrent
imported environments.

## Library audits

`leancil audit-library` checks compiled library theorems through independent kernel replay and
native axiom auditing. An elaborated `run_cmd` audit or `#print axioms` output is insufficient,
because the audited code can forge that output:

```sh
leancil audit-library --project . --module MyLib --prefix MyLib. --prefix MyLemmas. \
  --axioms propext,Quot.sound,Classical.choice
```

- It runs `lake build` for each `--module` in the package, resolves `LEAN_PATH` with
  `lake env`, and takes the import closure of the listed modules outside the toolchain.
- Every module in that closure is kernel-replayed with the pinned `leanchecker` routine. A CIL
  module skips replay only when it and every module it imports are byte-identical to the
  verifier's certified library.
- `leancil-audit` then reads those replayed oleans with `loadExts := false` and audits every
  `theorem` they declare under a prefix: private theorems by their user name, auto-generated
  ones included. A prefix names whole components, so `MyLib.` and `MyLib` match `MyLib.foo` but
  not `MyLibrary.foo`.
- It fails when any prefix matches no theorem, when an axiom closure leaves `--axioms` (default
  `propext`, `Quot.sound`, `Classical.choice`), or when an olean changes during the audit.
  On success it prints the theorem count per prefix and the union of the axioms used.
- `--results results.json` writes the audited modules, counts, axioms and rejected theorems.

The package must pin the bundled Lean toolchain; it need not depend on `leancil`. Unlike
`verify`, the audit reads the package's own build directory rather than a fresh copy, so it
certifies the replayed bytes. It does not certify that they were compiled from the current
sources. Building
runs the package's Lake configuration and elaborators; the replay and the audit do not.

## Limits

These limits apply wherever a command reads a consumer package: `verify --proof-root`,
`verify-batch`, `gates`, `export-contracts`, and `workspace` and `watch` over such a package:

- Only Lean source packages are supported. Local path dependencies, custom Lake cache
  directories, symlinked sources and native/precompiled dependencies are not supported.
- Build/artifact directories (`.lake`, `.git`, `artifacts`, `generated`, `bin`, `obj`, `.work`)
  are excluded, and `verify --proof-root` also excludes the selected extraction output directory.
  `verify-batch` and `gates` exclude no output directory, so keep each output under an excluded
  directory or outside the package. Place handwritten proofs outside them, and keep the
  `generatedRoot` of `gates` outside them too, since its generated proofs must be consumer sources.
- `Extracted.lean` is reserved for the selected artifact; do not keep another copy among
  consumer sources.
- Lake configuration and Lean elaborators are executable code, so run these commands only on
  packages you trust.

## Publishing verified contracts

A library producer runs [`leancil export-contracts`](CLI.md#export-contracts) on a manifest.
The command checks every selected export with fresh ordinary verification, an exact canonical
contract theorem, extraction-certificate audit and independent kernel replay. It publishes a
sidecar only after every export and the final input checks succeed. A caller imports the sidecar
as [contract interfaces](CONTRACT-INTERFACES.md) describes.

```json
{
  "schema": 1,
  "assembly": "bin/Lib.dll",
  "proofRoot": "proofs",
  "interface": [{ "module": "Lib.Contracts", "source": "proofs/Lib/Contracts.lean" }],
  "exports": [{
    "method": "Lib.Library::AddOne(ulong)",
    "artifact": "artifacts/AddOne",
    "contract": "Lib.Contracts.addOne",
    "theorem": "Lib.Proof.addOne_correct"
  }]
}
```

Paths are relative to the manifest. Unknown and duplicate JSON properties are rejected.

- Each artifact must already contain an extraction identity and a `verification.json` naming
  the author's proof source. The recorded method must be the export entry, its DLL must match
  `assembly`, and its execution profile must be an exact built-in profile.
- The consumer package under `proofRoot` must have resolved pinned dependencies.
- One method may list several artifact entries for different profiles; duplicate method/profile
  pairs fail.
- Each `interface` source must be byte-identical to the module of that name under `proofRoot`,
  the module the author proof compiled against, so the published text is what was audited. The
  text is published with CRLF read as LF, as Lean reads it, so the interface digest does not
  depend on the checkout's line endings.

The contract constant must have type `CIL.Safety.MethodContract` or
`CIL.Safety.OutcomeContract`. The named author declaration must be a theorem with the exact
canonical `Holds` proposition for the extracted program at entry zero. An unrelated theorem, a
proof definition, user-defined field notation or extra assumptions do not establish this
guarantee. The generated ExportAudit module imports the exact author proof copy in the same
fresh verification session.

Published interface modules must check with only the declared interface sources and the bundled
framework/toolchain. They cannot require private implementation proofs or an `Extracted`
module. Canonical contract closures are checked both in this isolated interface and in the
proof environment, and their exact results must agree. Custom axioms, sorry and
valueless opaque interface declarations are not exportable. Contract predicates and their
reachable definitions determine the closure digest; the name alone does not determine it.

Exports are public or protected, static, non-virtual, closed methods. A non-generic method
over primitive types uses sidecar format 1; a closed instance of a generic method, selected with
`typeArguments`, uses format 2 (see [closed method instances](TYPED-IMPORTS.md)). Open generic
methods and methods of generic types are rejected.

- A separately compiled derived class can import a protected base method's contract for a
  statically resolved call. Metadata that disagrees with the deployed DLL's visibility is
  rejected. Virtual dispatch across this boundary is not supported.
- An export that calls another library's contract is certified conditionally on that import
  (`HoldsGiven ... ImportsHold`); see [transitive contract imports](#transitive-contract-imports).
- RVA static sites are supported. Each certification records the exact scoped static
  identities, and the producer checks their set against the generated program in Lean.
- Typed sidecars carry named initialization premises, as the
  [sidecar schema](CONTRACT-INTERFACES.md#sidecar-schema-1) describes.
- An extraction with recorded static-value assumptions cannot be exported. This restriction does
  not weaken the extractor's admission or profile rules.

### Assumed contracts of native-backed or managed methods

An export whose method's body reaches a P/Invoke, or whose managed body LeanCIL admits, can publish
its contract without an implementation proof when the manifest states the assumption it rests on. Such an export gives
`assumption` and `profiles`, and no `artifact`, `theorem`, `program` or `referenceProfile`:

```json
{
  "method": "Lib.Accelerators::KeccakF(ulong&)",
  "contract": "Lib.Contracts.keccakF",
  "profiles": [{ "profile": "scalar" }, { "profile": "arm64-advsimd" }],
  "assumption": "KeccakF calls the zkVM keccak-f syscall, which permutes the 25-word state in place."
}
```

- `profiles` lists distinct built-in profiles; each gets an assumed certification.
- The method must be exportable as above, and either it, or a method of its own module that its
  body calls transitively, must be a P/Invoke, such as a `[DllImport]` declaration or the stub that
  a `[LibraryImport]` method calls, or its body must pass the admission `leancil extract` applies
  under each profile, with no imports or initialization assumptions, so it reads no mutable static
  state. Constant data it reads belongs to the pinned implementation. The assumption then replaces
  only the proof, as for a hash function whose specification a proof elsewhere covers. Taking a
  P/Invoke's address is not a call. None of a P/Invoke-reaching body's IL is validated, so its
  assumption must cover everything the method does, its managed code included.
- The contract's interface is checked as for a proved export: the published module must match its
  `proofRoot` module and compile on its own, custom axioms and sorry are rejected, and the closure
  digest is computed from it.
- The export records `assumption` under the interface digest, and the certification records it in
  place of the theorem, statement and statement digest, with no static identities or initialization
  assumptions. One method is assumed under all of its profiles or none.
- `--bundle` is rejected, since an assumed export has no proof to bundle, and the command prints
  the assumed exports.

A caller imports the sidecar as for a proved export, and its report names the assumption. A proved
export whose extraction relies on assumed contracts records them in `assumedDependencies` and the
command prints them, so callers of that export see the same assumptions; see
[assumed contracts](CONTRACT-INTERFACES.md#assumed-contracts).

Static identities are stable across separate extractions and body-only rebuilds. They use the
full assembly identity and full field name. `StaticWorldValid` describes the fields in its
descriptor list and permits other loaded immutable fields in the same valid registry. Its
`append`, `left`, `right` and `mono` lemmas support worlds over the same memory. Append
requires equal identities to name equal descriptors, so two exports that read one shared table
compose.

An export that can run after its tables are loaded, including a repeated call, should take
`StaticWorldValid published memory` as its precondition and restate it for the final memory in
its postcondition. `published` lists literal descriptors (identity, the field as the reading
instruction names it, and bytes) in an interface module. A published descriptor that differs from the extracted
one leaves the author proof unprovable, so no separate equality audit is needed.
`StaticIdentitiesAbsent` suits only a first-use contract: after the first call the field is
loaded and the premise is false.

[Forced full verification](FULL_VERIFICATION.md) proves `linkChecked` for the composed program
inside
`LeanCILFullComposition.certified`, which rejects conflicting descriptors and names both
fields. A published-certification import has no linked program; there the extractor's static
identity checks and the `StaticWorldValid` premises guard collisions. The raw `link` API is a
pure construction without that check.

The default output is `<assembly-simple-name>.leancil.contracts` next to the DLL;
`--output path.leancil.contracts` selects another path. Publication is atomic, and a failed
command leaves an existing sidecar unchanged. A sidecar binds the hash of the DLL it was
exported for and cannot certify a changed implementation. A body-only rebuild can keep the same
public interface and contract closure digests while its implementation hash and certification
change. Consumers check the selected deployment bytes and independently pin the interface with
`--import-interface-sha256 Lib=<digest>`.

`--bundle directory` also writes an immutable content-addressed source bundle:

- Its inventory binds the original producer inputs, complete consumer/dependency source
  closure, exact bundled framework sources, generated extraction and audit sources, and checked
  export statement metadata. The consumer's own `.lake/packages/leancil` copy is omitted
  because `framework/` already pins those sources.
- Every bundled file must match the hash taken in the export's input snapshot, which includes
  the framework sources; a change fails the export before the bundle or sidecar is published.
- The bundle contains no compiled DLL, `.olean`, local receipt or build cache. The selected
  implementation DLL remains a separate input.
- The bundle publishes before the sidecar, and the sidecar records its source locator.
- A source bundle is not proof certification and is not accepted as a trusted cache.
  [Independent verification](FULL_VERIFICATION.md) of a published library is a separate
  workflow.

`bundle.json` also records `frameworkKey`, the strict compatibility key that the sidecar
carries, and `leanCilRevision`, the leancil revision pinned by the producer's `proofRoot`. The
revision is diagnostic: it names the sources to rebuild with, while acceptance compares only
the framework key and file hashes. Any change to the framework sources under `CIL/` or to the
toolchain changes the framework key, so a verifier rejects sidecars and bundles exported with
another framework. Re-export with the verifier's LeanCIL revision, or verify with the revision
the bundle records.

## Published contract imports

A consumer can verify a caller against an imported contract without the library's
implementation proof package. Supply the contract sidecar and the independently obtained
implementation SHA-256 and interface digest during extraction, as
[contract interfaces](CONTRACT-INTERFACES.md) describes; that page also states the form the
caller theorem must have and what the result establishes. Only the interface source modules are
supplied to the consumer, and the full-verification locator is not fetched.
[`leancil resolve-imports`](CONTRACT-INTERFACES.md#resolving-imports-from-sdk-assets) locates
the sidecars and implementations in SDK output; the pins, caller audit, kernel replay and
deployment obligations are required as without it.

An imported method takes primitive integers, byrefs to them or to library structs, and
`Span<T>` or `ReadOnlySpan<T>` of a primitive integer `T`; the caller passes a span as one
`.bufferSpan` value, the argument shape the contract's `args` must give it.

The interface stage rejects undeclared dependencies and forbidden declarations and checks each
canonical exported-constant [closure](CONTRACT-INTERFACES.md#sidecar-schema-1), so a
postcondition helper cannot change behind an unchanged name and retain its old closure digest.
Framework and toolchain stopping uses the constant's defining module and ignores its namespace.

The implementation proofs are not elaborated or replayed. The axiom audit applies to the caller
theorem; imports are explicit hypotheses.

Reports identify these imports as `published-certification`; their fields are listed under
[verify with imported contracts](CLI.md#verify-with-imported-contracts). The publisher's
certification is an explicit trust input. A digest does not prove that certification.
Deployment must provide the exact implementation and satisfy the imported contracts.

Proof reuse keys bind interface/closure digests, interface source bytes and `ExtractedImports`,
independently of library implementation hashes and provenance. Each cache hit checks current
DLL/sidecar/profile identities and writes a new report with current deployment records.
`--fresh` bypasses proof reuse.

## Transitive contract imports

A library can export a theorem conditional on its own imports. Its exact statement is
`CIL.Safety.HoldsGiven Extracted.program Extracted.ImportsHold
(fun linked => CIL.Safety.MethodContract.Holds contract linked 0)`, with the corresponding
canonical `OutcomeContract.Holds` for an outcome contract. The producer freshly checks that
statement and records the dependency identities. It does not claim that the open extracted
prefix is closed.

Supply every graph node with `--import`, `--import-sha256` and `--import-interface-sha256`;
`--import-implementation` selects its DLL path. A dependency record binds its full assembly
identity, implementation SHA-256 and interface digest, and each dependency must match the
independently pinned node. A shared dependency has one identity and one selected
implementation. Conflicting hashes, missing nodes and cycles fail before extraction, and a
cycle error names the complete cycle path. The per-node checks are in
[transitive imports](CONTRACT-INTERFACES.md#transitive-imports).

The extraction identity records all nodes in `importGraph`. A verification report records their
deployment bindings in `contractDependencies`. Only methods that the selected App
entry calls receive import slots. Published certifications remain the stated trust boundary for
library implementations; caller proofs remain conditional on the published contracts. A source
bundle or graph digest does not prove that those contracts hold.

`MethodContract.relocateGiven` and `OutcomeContract.relocateGiven` turn a prefix proof into a
contract at a relocated entry. They require an explicit closed completion, its prefix relation,
satisfaction of imported contracts in that completion, and a relocation of the completion into
the target program. Transitive graph implementation changes conservatively invalidate proof
reuse. Initialization premises propagate through these conditional exports as the
[sidecar schema](CONTRACT-INTERFACES.md#sidecar-schema-1) describes. Constructor-initialized
field values cannot be exported.

## Consumer proof API conventions

Consumer proof packages targeting current LeanCIL follow these conventions to avoid brittle
boilerplate and name clashes:

- **Method indices in snapshot walks**. Use the index from `bind_method` or `bind_callee`
  directly in the contract. The snapshot walker unfolds the index to find the method's
  instructions and reuses that lookup when deciding which steps need fresh memory facts.
- **Methods with only output arguments**. When the contract's output type is visibly `Unit`,
  `cil_contract_returns` supplies `()` directly. This avoids inferring the output from an empty
  result list before applying any `using` hints to the readbacks.
- **`bind_entry` `Checked` theorems and local addresses**: `bind_entry ... allocating` emits
  derived theorems `Checked.wellFormed`, `Checked.staticWorld`, `Checked.writableHomes`, and
  `Checked.completeHomes` alongside `setup`, `entryMemory`, and `frame`
  ([binding reference](PROOFS-BINDING.md)). Use `enter.staticWorld valid.wellFormed world` rather
  than applying `enterFrame_preserves_static_world` directly to `enter.setup`. Both snapshot and
  loop stepping discover `WritableHomes`, `CompleteWritableHomes`, and `WellFormed` directly from
  `LoopFrame` and `Checked` hypotheses. A bare `invoke` over symbolic memory stops at `ldloca`
  because `enterFrame` allocates opaque local homes that do not reduce on an abstract frame;
  operator and helper proofs that take local addresses therefore start with
  `bind_entry ... allocating` and `entry.checked` rather than bare `invoke`.
- **Null-reference local initialization**: `CIL.Safety.makeLocal_reference_null` is provided by
  `CIL.Safety`; remove any consumer-defined lemma with the same name under `open CIL.Safety`.
- **Static byte-span getters**: `newobj ReadOnlySpan<byte>(void*, int)` returns a read-only
  `.bufferSpan` view (`writable := false`), and `MemoryMarshal.GetReference` on it returns a
  `.readOnlyReference` whose read-only restriction is preserved across `Unsafe.As` and `Unsafe.AsRef`.
  State getter contracts over `.bufferSpan` with `SpanView.validate`, proved via
  `StaticBindingValid.spanView_validate`, `SpanView.validate_of_access`, or
  `SpanView.validate_of_read`. `cil_contract_steps` steps `ldsflda`, `newobj ReadOnlySpan<byte>`,
  and `ret` automatically at default `maxRecDepth` (including 512-byte literal tables) when
  `StaticWorldValid` and `WellFormed` are in scope, binding accessible names `staticMemory`,
  `staticRef`, `staticWorld`, `staticBinding`, `staticBelow`, `staticGrown`, `staticRead` (at the
  concrete byte count, matched directly against a closed named byte table in the goal's
  postcondition via `StaticBindingValid.read_of_bytes` when equal), and `staticSpanValid`.
  Composing a getter's `Holds` inside a caller's snapshot walk unpacks its `SpanView.validate`,
  `read`, and `form` postcondition facts so `MemoryMarshal.GetReference` and `ldobj` continue in
  the same walk.
- **Automatic precondition discharge and rereads**: `cil_contract_steps` and `cil_contract_call`
  unpack bundled consumer `Prop` structures and `Prop` `def`s (such as `CallingConditions`),
  `MethodContract.pre` hypotheses, `List.Pairwise`/`List.Nodup` distinctness, and `bind_entry`
  `Checked` fields, support `EntryHome`/`NumericEntryHome`, `List.map` and non-literal view lists,
  abstract `ValidCall` tails, single-output constructor stepping directly from
  `(Memory.WellFormed, access ... true = .ok ())` (`ValidCall.of_writable`), and by-value
  aggregate wrappers on frame entry, derive pairwise (`List.Pairwise`, quantified, and
  pointwise) local-home distinctness and apartness from `WritableHomes` (including opaque `slots`
  witnessed by `slots[i]? = some (.bytes k h)`), discharge operand-word, 32-byte `.ldobj`, and
  vector loads (`Vector128`/`Vector256.LoadUnsafe` with or without literal offset, `Unsafe.Read`,
  `Unsafe.ReadUnaligned`, `MemoryMarshal.Read`) of caller operands after frame entry (including
  across a hand `WP.enter`), carry caller `read` and `ldarg` reference formation across a hand
  `WP.enter`, discharge reads across `split` equalities and watermark-weakened `MemoryBelow`
  chains, derive post-entry `form` and 8-byte output store transport (`stind .i8`, `stfld`,
  primitive `stobj`) from caller `ValidCall` across `EntryMemory`, `MemoryBelow`, and `enterFrame`
  (including `.setup`-only entry bundles) in both stepping and `cil_contract_call`, synthesize
  out-parameter writes for unsigned and signed `Math.BigMul` (`UInt64` and `Int64`) targeting
  caller outputs or `ldloca` `.word64` local homes (updating `LocalSnapshots`), carry output-only
  `ValidCall` (`ValidCall.outputs_only`) and per-input reads across `Confined` calls without
  requiring unrelated earlier inputs to be apart from the written output, carry `read` facts across
  apart writes and `Confined` calls (unpacking `List.Pairwise`/`List.Nodup` distinctness and
  reducing `MethodContract.footprint`) for `ldobj`, `ldind`, `ldfld`, and vector slice rereads,
  discharge 32-byte and arbitrary-width aggregate `stobj` stores (including `numberBytes`,
  `List.replicate`, `sequentialWordBytes`, and consumer-defined byte helpers with length lemmas in
  `[facts]`) into valid caller outputs, resolve local slots directly on folded `bind_entry` frames
  after `cil_contract_call`, normalize empty entry frame local lists (`Frame.locals := []`) via
  `cil_normalize_frame`, continue across empty-footprint calls without local homes, rewrite
  pure-call `after = before` and output-fixing `output = e` postconditions (including on
  memory-writing calls, tuple outputs, and behind a `def`) in the active goal target while keeping
  `called`, `output`, and `call` in context, prefer caller `ValidCall` over post-entry `localValid`
  when preparing slice loads, transport registered `@[cil_input_below]` terms (alongside
  `ArgumentView.bytes` and `ArgumentView.word`) back to caller memory across local stores
  (`storedLocal*`), call outputs, non-snapshot call facts, private-home snapshot readbacks, `with`
  walks, `ite` branch guards, `frameReadback`, and remaining goal targets (using single-pass
  DAG-memoized structural congruence in `cil_transport_inputs`, plus
  `ValidCall.input_bytes_after_below`, `ValidCall.input_word_after_below`, and
  `ValidCall.input_snapshot_after_below`), evaluate 128-bit, 256-bit, and 512-bit SIMD intrinsics
  (including arbitrary valid concrete immediates via `reduceEvalIntrinsicImmediate`,
  `Vector128.AllBitsSet` / `CIL.Vector.intrinsic_ones128`, and AVX2/AVX-512/AdvSimd/SSE/BMI1
  operations) via `@[cil_eval]` without unfolding vector payloads during `stobj` or local-snapshot
  stepping, refold expanded `Frame.mk` back to a folded `enterFrame` frame at `.ret` via
  `leaveFrame_eq_of_owned_eq`, unfold `MethodContract.pre` on non-`let` local hypotheses on `invoke`
  goals and kernel `.proj` contract projections in `cil_unfold_contracts`, provide
  `cil_contract_returns` (applying `MethodContract.Holds.returns` or pairing `frameConfined` on raw
  `WP` postconditions, unfolding `MethodContract.post` and consumer `Prop` postconditions, folding
  tiled `numberBytes` readbacks against `BitVec` append or arithmetic `Nat` sums, bridging
  `BitVec.ofNat 64 (byteNumber (view.bytes mem))` to `view.word mem 0` via
  `ArgumentView.ofNat_byteNumber_eq_word`, accepting `using [defs]` to unfold consumer definitions,
  closing matching conjuncts from `frameReadback` / `frameReadback_*`, `True`, or bounded `rfl`, and
  leaving any unclosed conjuncts as remaining goals) and `cil_contract_rfl` (fast-failing bounded
  equality / tiled `numberBytes` / `frameReadback*` discharge with first differing `actual` vs
  `expected` subterms), and substitute `CallResult.post` output
  equalities before flag-negating `ceq`/`xor`, snapshot `stloc`, and `ret` steps. `cil_contract_construct` closes both its `wellFormed` side goal
  (across `enterFrame`, `write`, `CallResult`, `EntryMemory`, `LoopFrame`, `FrameInvariants`,
  `ConstructStorage`, `And`, and `MethodContract.pre`) and standard storage/length/`ValidCall`
  `precondition` goals automatically when derivable from context, leaving unproved side goals
  untouched, and its `issued` activation bound from the context's `nextIdentity` growth;
  `cil_contract_construct (snapshots := ..)`, `cil_carry_construct`, and a subsequent
  `cil_contract_steps (snapshots := ..)` carry `LocalSnapshots`, `LoopFrame.homes`,
  `Checked.completeHomes`, `FrameInvariants.formed`, and retained home access across a hand
  `enterFrame` and `newobj`, and `ConstructStorage.after_write_leaveFrame`,
  `ConstructStorage.after_write_leaveFrame_self`, `ConstructStorage.owned_fresh_cons`,
  `Confined.write_after_below_leaveFrame`, `leaveFrame_preserves_memory_below_of_enterFrame`,
  `owned_fresh_nil`, `owned_fresh_list_cons`, `owned_fresh_cons`, and
  `leaveFrame_cons_preserves_memory_below` retire frames that own construct temporaries.
- **Upgrading existing consumer proofs**: Because `cil_contract_construct` closes derivable
  `wellFormed` and storage `precondition` goals automatically, remove explicit
  `case wellFormed =>` and storage-only `case precondition =>` blocks that follow it (otherwise
  Lean reports `Case tag ... not found`). Because memory-writing calls whose postcondition fixes
  an output now substitute that output into the active goal, remove manual `rw [...]` steps on
  `output_N` after such calls, or pass `with` to keep `output_N` unrewritten in the goal.
- **Post-walk naming and carried-fact shadowing**: `cil_contract_steps (snapshots := ..)` carries
  `ValidCall` under fresh inaccessible names across local stores and calls so the caller's `valid`
  hypothesis stays unshadowed, while `StaticWorldValid`, `CompleteWritableHomes`, `WritableHomes`,
  and `AccessBelow` restate under their original names at each later memory (and
  `cil_contract_prepare_allocating` restates `world` at the entered memory). Extract any
  entry-memory `world` or `homes` facts needed after stepping before running the walk. Both plain
  and snapshot walks (as well as `cil_contract_call ... with called output call` and
  `cil_contract_construct (snapshots := ..)`) expose stable accessible aliases — `have`-bound for
  `Prop` aliases so `generalize ... at *` never traverses proof terms, and `let`-bound for
  `lastLocalMemory` — and refresh `lastCall*` whenever a newer `CallResult` enters context:
  `lastCall` (the newest `CallResult`),
  `walkBelow` (the cumulative `MemoryBelow` chain ending at the walk's final memory),
  `lastCallBelow` (the `MemoryBelow` chain ending at `lastCall`'s entry memory, synthesized from
  `EntryMemory` or `enterFrame` even when zero stores precede `lastCall` and exposed even when
  `lastCall` writes caller memory), `walkHomes` (the `CompleteWritableHomes` at the walk's final
  memory, or `lastCall`'s entry memory when final memory has none), `lastCallHomes` (the
  `CompleteWritableHomes` at `lastCall`'s entry memory, paired with `CompleteWritableHomes.lower_le_nextIdentity`
  and `WritableHomes.lower_le_nextIdentity`), `lastCallGrown` (`caller.nextIdentity ≤ lastCallEntry.nextIdentity`),
  `lastCallPost` (exposed when `lastCall.post` was transported from entered or local-store memory
  to caller memory via `@[cil_input_below]`), `lastLocalMemory` / `lastLocalWrite` (the newest
  snapshot local-store memory and write fact from the walk, avoiding dependence on numbered
  `storedLocal_N` / `localWrite_N` names), and on postcondition goals (both framed `leaveFrame`
  goals and frameless goals, across direct writes, `initobj`, symbolic lane writes via
  `Confined.write_element`, `CallResult` final memories, multi-write / half-store /
  upper-half-repair sequences, trailing local stores, and `ConstructStorage` empty-footprint
  `Confined []` frames), `frameLeaveBelow` (`MemoryBelow` on framed goals), `frameReadback` (and
  `frameReadback_N` for additional footprint entries on multi-output contracts: direct, transported,
  or tiled output `read` across `leaveFrame` and `@[cil_input_below]`, with trivial tuple
  projections reduced), and `frameConfined` (`Confined fp caller final`). Snapshot walks accept
  `with memory result evidence` to name their earliest composed call, and `cil_contract_call`
  accepts `with memory result evidence` to introduce the continuation and refresh `lastCall*`.
- **Concrete safety and refutation fixture memories**: `CIL.Safety.FixtureMemory` (re-exported by
  `import CIL`) provides three layers sharing `FixtureCallable`, using `decide +kernel` by default
  for `descriptorsFit`, `StaticDescriptorsCompatible`, `validCallCheck`, and `allocationsViewsValid`
  (so large static descriptor tables elaborate at default `maxRecDepth`) and depending only on
  `[propext, Classical.choice, Quot.sound]`: arbitrary allocation/view lists
  with decidable `WellFormed` and `ValidCall` checks (`memoryOfAllocations`, `allocationsViewsValid`,
  `memoryOfAllocations_wellFormed`, `validCallCheck`, `validCall_of_check`, `staticWorld_of_empty`,
  `memoryOfAllocations_call`), per-buffer `FixtureBuffer` and `bufferMemory` supporting per-buffer
  size, alignment, view offset/length (such as a 32-byte view inside a 40-byte alignment-8
  allocation), read-only/write-only views, uninitialized outputs (`bytes := none`), sparse
  `(offset, byte)` layouts (`sparseByte`, `sparseBytes`, `FixtureBuffer.sparse`), and symbolic
  payloads (`bufferMemory_wellFormed`, `bufferMemory_access`, `bufferMemory_read`,
  `bufferMemory_read_exact`, `bufferMemory_validCall`, `bufferMemory_call`, `cil_fixture_check`;
  frame allocations must carry labels below the allocation count, `Allocation.labelBelow`, which
  `cil_fixture_labels` checks),
  and uniform read/write buffers (`fixtureRef`, `fixtureView`, `fixtureMemory`,
  `fixtureMemory_wellFormed`, `fixtureMemory_access`, `fixtureMemory_read`,
  `fixtureMemory_read_exact`, `fixtureMemory_validCall`, `fixtureMemory_staticWorld`,
  `fixtureMemory_staticWorld_compatible`, `fixtureMemory_call`).
