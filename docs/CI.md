# Verification CI

<!-- audience: maintainers -->

This page describes how `.github/workflows/verification.yml` selects and runs the
[verification suites](VALIDATION.md#suites), how the certified library, toolchain and tools reach
the suite jobs, and what the proof-cost and documentation checks enforce. Read it before changing
the workflow, the selection scripts or a documentation marker.

## Jobs

All jobs run on `ubuntu-26.04`. A newer run on the same ref cancels the one in progress. Uploaded
artifacts are kept for 14 days.

| Job | Name | Limit | Does |
| --- | --- | --- | --- |
| `select` | `Select verification suites` | 5 minutes | Checks documentation, selection and library preparation, then selects suites and proof-cost sources |
| `prepare` | `Prepare certified Lean library` | 45 minutes | Installs the toolchain and reuses or builds the [certified library](#certified-library) |
| `tools` | `Build extractor, examples and shared fixtures` | 10 minutes | Tests suite helpers and builds the tools every suite job restores |
| `suites` | `Verify (<suites>)` | Per group, at least 30 minutes | Runs one group of suites; at most eight jobs run at once |
| `consumer` | `Consumer fixture` | One worker after the suites | Calls the [consumer workflow](CONSUMER-CI.md) with the prepared library |
| `proof-cost` | `Proof cost report` (`Proof cost` on pushes) | 10 minutes | Compares or publishes [proof cost](#proof-cost) rows |
| `verify` | `Build and verify` | 5 minutes | The [required check](#required-check) |

`prepare`, `tools`, `suites` and `consumer` are skipped when selection reports that no suite is needed. In that case,
the suite helper tests run in `select`. These include `dotnet run --file Tests/SourceDiagnostics.cs`,
which checks the optional [C# analyzer](CONSUMERS.md#c-source-diagnostics) against Debug and
Release compilations and compares the emitted assemblies with analysis enabled and disabled.

The helper checks of `select` and `tools` run concurrently, one per processor. The log groups each
check's output under its command and exit status. When a check fails, the others still finish and
the step then fails. `Tests/BatchInputs.cs` edits the checkout, so it runs before the others. Add a
check to a concurrent list only if it neither changes the checkout nor reads what another changes.

## Suite selection

The selection job runs `dotnet run --file Tests/GeneratedRegexes.cs` on every verification
run. Declare patterns in `Extractor/`, `scripts/` and `Tests/` as `[GeneratedRegex]`
static partial properties. The check uses the SDK's C# parser to distinguish calls and
constructors from comments and string fixtures.

Pushes to `main` and manual runs execute every automatic verification suite (the scaling
microbenchmark suites `lookups`, `stepping`, `scaling` and `excluded` run in
`.github/workflows/benchmarks.yml`, and `exceptionlint` runs in
`.github/workflows/exception-lint.yml`, both manually triggered instead of on PRs or `main`). A
pull request runs the automatic suites that own a changed file. A suite owns its entry script and,
transitively, the `Tests/` and `Examples/` sources that script names, its file-based includes and
the Lean modules those import.

| Changed path | Suites selected |
| --- | --- |
| `README.md`, Markdown under `docs/` or `skills/` | `docs` only |
| Other Markdown, `LICENSE` | none |
| `scripts/CheckPublishedRelease.cs`, `scripts/CI/PublishedRelease.cs` | `core-replay` for the generated Lean reader checks, plus any other owners |
| `scripts/TestReleasePublication.cs` | its owners, if any |
| A workflow file other than `verification.yml` or `consumer.yml` | none; that workflow runs its own jobs |
| Opt-in `CIL/` modules not reachable from `CIL.lean`, extracted imports, the auditor or observation hooks (such as `CIL/Embedding/`, `CIL/Safety/Embedding/`, `CIL/Safety/AllocationRefinement.lean` and its renaming helpers, and `CIL/Safety/LoopScaffold.lean`) | suites that transitively import them, plus `docs` (falls back to all if unowned) |
| Pure ISA-model SIMD leaf modules (`CIL/SIMD/{AES,AVX,AVX2,AVX512,AVX512DQ,AdvSimd,ArmBase,BMI1,BMI2,SSE,Sha3,X86Base}.lean`) | `core*`, `dispatch`, `divrem`, `docs`, `evidence*`, `exportsprofiles`, `gates`, `intrinsics*`, `templates`, `unsafe*` |
| `StrictBinding.lean`, `StrictBinding/` | `assemblies*`, `audit`, `cli*`, `core*`, `docs`, `imports`, `workspace`, every `exports*` partition and any direct owners |
| Isolated `Extractor/` subsystems (`ProofOutline*.cs`/`OutlineInstructions.cs`, `ExceptionLint.cs`, `Blockers.cs`, `Template*.cs`, `ProofGates.cs`/`ProofBindingCatalog.cs`, contract-export bundle/manifest/metadata helpers) | their subsystem suites plus `blockers` and `docs` |
| Other `CIL/`, `CIL.lean`, `Extractor/`, `Examples/Assembly/`, `Examples/FSharp/`, `Tests/Support.lean`, `scripts/CI/ExportVerificationSuites.cs`, a script compiled into the extractor | all |
| A file some suite owns | its owners |
| Any other path, including `verification.yml` and build configuration | all |

The `Select verification suites` job builds `scripts/CheckPublishedRelease.cs` and runs
`scripts/TestReleasePublication.cs` with simulated releases. Both checks run even when the
pull request selects no suites. The [live release check](performance/LibraryDistribution.md)
requires a published package and runs outside CI.

The `docs` suite also owns each example file that a `sh run` block names. Selection includes
exactly the selected suites: grouping them into jobs adds no suite. Test the selection rules and
the final gate locally with `dotnet run --file scripts/TestSelectVerification.cs`; it needs no
Lean build or fixture SDK project.

## Required check

The required `Build and verify` check always runs. Selection must succeed, every selected job
must pass and every unselected job must be skipped. Keep this aggregate check required, since
individual matrix jobs may be absent on a PR. The last step runs
`dotnet run --file scripts/SelectVerification.cs -- --require-success` against the results
of the upstream jobs. The selection tests exercise all 9,216 combinations of those statuses
and the two selection flags.

The consumer fixture runs on main, manual runs and PRs that change its workflows, actions,
example, planning, library preparation or toolchain inputs. It runs after the suites with one
worker and the same certified library. The proof package pins the workflow's own checkout.
Its [example manifest](../Examples/Gates/leancil.gates.json)
verifies wrapping addition and requires a checked refutation of a subtraction build.
The required check reads the merged artifact for this commit and checks both verdicts,
including the program comparison and the refutation of the production contract.
The `tools` job runs `dotnet run --file scripts/TestConsumerWorkflow.cs` after building the
extractor. These checks exercise the planner and required results against incomplete, stale,
duplicate and failed results, and skipped or cancelled jobs.

## Suite jobs

Selection assigns the longest remaining suite to the runner with the least estimated work. It
charges each job for setup and adds the measured library time to the shortest selected suite
when the change calls for library measurement. The library step has a 20-minute timeout.
Each job holds up to twelve suites.
Its target duration is the larger of 110% of the longest active automatic suite and 105% of one
eighth of the full automatic run's suite and library time, so a full run packs into one balanced
wave across the eight runners without spawning single-suite tail jobs.
Small selections use fewer runners. Jobs start longest first, with up to eight running at once.

- The duration table `scripts/CI/verification-durations.json` records the source runs. For each
  automatic suite it uses the median of the elapsed times from its log group plus the time to
  measure its verified outputs in that run. Manual suites keep their last estimates. The library
  estimate is the median of the library measurements. Setup is the median job time left after
  subtracting suite and library work.
  Where a suite has been split, fixture times in the listed runs apportion its estimate across
  the parts. A suite without an estimate runs alone.
- `dotnet run --file scripts/EstimateVerificationSchedule.cs -- --jobs` prints the groups,
  total runner time, mean and longest job, and wall time for all automatic suites. Append
  `--no-libraries` for a PR that skips test-library measurement. This also regroups the suites.
  Append `--timings <file>` last to estimate those groups with a separate run's measurements.
  The file uses the duration table format and must cover exactly the current automatic suites.
  Only a sample supplied with `--no-libraries` may set `librarySeconds` to zero. The repository
  table sets the groups and includes per-suite proof measurements. To estimate a run that
  skips those measurements too, supply a sample with just the suite wall times.
- A job's time limit is the largest of its members' (90 minutes for `imports`, 120 for each
  `exports` partition and 30 for any other suite) and at least twice the job's measured time,
  rounded up to ten minutes. Only a job that measures the test libraries includes that work
  in its time limit.
- A job is named for its suites, or for its longest suite and the number of others when it runs
  more than three, so job names change when the durations do. Only `Build and verify` is a stable
  check name.

Each member of a job runs in its own process with its own cache, transcript and trace label, in
the checkout a full local run shares between all suites. A failure does not skip later members,
and any member failure fails the job. The log folds each member's output under its name, a failed
member raises an error annotation that names it, and the job summary lists every member with its
result and time.

Within a generated proof batch, requests with the same extraction manifest, proof path and
assembled Lean source share one elaboration and kernel replay. The verifier audits each requested
theorem, writes its verification report and checks each output against its assembly.
Each shard streams its cases into a single source file. Reports share its digest, checked
before and after proof execution. A printed `sorryAx` anywhere in the batch fails the batch.

The generated outline checks run in `outlines` (representative control, object and buffer cases
selected from `Tests/ProofOutlines.cs` with `--group core`; `--group control|objects|buffers` and
`--case name[,name...]` remain available locally) and `outlines-components` (struct, receiver-loop,
word-reader and saved-local component outlines).

## Certified library

The `prepare` job provides one kernel-replayed library of `CIL` and `StrictBinding` per workflow
attempt and passes its artifact ID, the run that uploaded it, its archive digest and its manifest
digest to the suite jobs as job outputs. A rerun of failed suite jobs keeps the producer's artifact ID.

For a standalone proof, the `Selecting certified library scope` trace event records the extraction
directory in `cwd`. Its `command` starts with `whole` or with `closure` followed by the import roots.
The request can differ from the library used. A prepared whole library can satisfy a closure
request. The certificate in `verified.json` records the actual build, key and module list in
`libraryBuild`, `libraryKey` and `libraryModules`.

### Donors

`scripts/FindCertifiedLibrary.cs` looks for a library that an earlier run certified, in this
order:

1. Runs of this commit.
2. On a pull request: the ten most recent runs of the same PR whose heads are ancestors of its
   current head, nearest first. The PR and the donor must belong to this repository; forks and
   force-pushed nonancestors cannot donate.
3. On a push: runs of at most ten merged PRs of this repository whose merge commit is this push and
   whose complete Git tree matches it exactly.
4. The `main` push of the checkout's first parent.
5. At most ten recent successful `main` pushes, for a base run that skipped preparation or has no
   artifact.

A candidate needs a successful `prepare` job, the manifest digest that job logged, and an artifact
with at least a day of retention left. A PR or merged-tree run donates even if its suites failed or
are still running, since only the `prepare` job produces the library. The digest is read from the
donor job's log, never from the artifact.

The lookup and proof cost scripts use .NET with the step's `GH_TOKEN` for read access to this
repository. They do not require the GitHub CLI or use a local login. Only log and artifact
downloads follow a redirect, once and over HTTPS, without forwarding the token.
If a proof cost ZIP cannot be downloaded, lookup continues with the next candidate commit.
A downloaded file with an invalid digest still fails the comparison.

Transient HTTP failures (408, 429, 500, 502, 503 and 504) get at most two retries, after one and
two seconds. An unavailable listing, job, artifact or log skips that candidate instead of aborting
the search, and a failed response never supplies evidence. If no candidate qualifies, CI builds
from source.

### Reuse and replay

`scripts/PrepareLibrary.cs --reuse` rechecks the library key, the source binding and every file
against the donor's logged manifest digest. A donated library is trusted because this repository's
CI produced it: that run kernel-replayed every module and logged the digest.

Reuse skips kernel replay (`--producer-replayed`) only when GitHub metadata shows the donor ran
reviewed producer code:

- a push of a commit reachable from `refs/heads/main`, or
- the run of exactly one same-repository PR into `main` whose head commit holds the same Git
  objects as its merge base with the PR's base commit at every
  `CertifiedLibraryDonor.ProducerPaths` entry: `.github/workflows/verification.yml`, `scripts/` and
  the root .NET build files. The merge that run built therefore ran `main`'s producer code.

A stacked PR, a fork, any other run or unavailable metadata replays the library as a fresh build
does; a PR that changes the workflow or `scripts/` can log a digest for a forged library, so any
reuse of it replays. These checks do not rely on the branch filters of the donor queries.

When reuse fails and a donor was restored, CI tries `--incremental`, which authenticates every
donor file, rebuilds what the changed sources affect and kernel-replays every module of the
result. If that fails, or there is no donor, CI builds from source and replays everything.
The interpreter imports the numeric search tree and assembly-name spelling independently of the
metadata row decoder. A change confined to the decoder rebuilds its extraction and binding
dependents. Changes to either shared definition also rebuild the interpreter modules that use it.
[Certified library preparation](VALIDATION-COVERAGE.md#certified-library-preparation) describes
the `PrepareLibrary.cs` modes and their tests.

CI does not restore compiled libraries from the GitHub Actions cache: a cache's source key and
self-described file hashes cannot authenticate the native auditor or establish that compiled
modules came from those sources.

### Identity

A library's identity covers the toolchain, `CIL.lean`, `CIL/`, `StrictBinding.lean`, `StrictBinding/`,
`lake-manifest.json` and the library view of `lakefile.toml`, which is the file the library is built
from: the checkout lakefile without blank lines, comments and plain `[[lean_lib]]` tables naming a
library other than `CIL` and `StrictBinding`. Package settings, dependencies, those two libraries,
the `leancil-audit` executable and any library with
further keys stay in the library view. Adding or removing a test library therefore keeps both the
identity and incremental donors; checkout inputs, such as session cache keys, hash the complete
lakefile. `Tests/LibraryConfiguration.cs` checks both directions.

### Publication and transfer

A run uploads the library it built. After exact reuse, a `main` push uploads the library so it
can supply later PRs directly. Runs with the consumer fixture also upload after reuse so the
fixture can authenticate a library from the current run. Suite jobs take this run's artifact
when available. Other PRs that reuse a library download the donor's artifact directly.

The pinned .NET SDK writes and restores one authenticated tar/zstd library archive.
[Library distribution](performance/LibraryDistribution.md) defines the format, the restore
checks, the raw-file donor case and how to measure them. The separate Lean toolchain archive
uses the same SDK compression API and preserves links.

`scripts/TestFindCertifiedLibrary.cs` covers `main` pushes, unchanged and changed PR producer
paths, non-main bases, forks, PR entry and head mismatches, unreachable pushes, ambiguous main
refs, unknown merge bases and other runs.

## Toolchain and shared tools

The preparation job searches for a certified library donor while it installs and packages Lean.
Each suite job downloads the toolchain, certified library and shared tools in sequence. The
runner rewrites the job's event file at each step, and the download action reads it at startup.
The authenticated toolchain and library restores run in parallel. Both must succeed before
verification starts.

After SDK setup, `scripts/Toolchain.cs` chooses the pinned elan 4.2.4 installer for Linux x64,
Linux ARM64, macOS ARM64 or Windows x64. The release matrix checks the expected runtime before
installing. Download attempts have a 150-second limit and one retry after 30 seconds. A SHA256
mismatch fails before extraction. The installer runs directly in a fresh `ELAN_HOME` under the
runner's temporary directory. Lean and Lake must both resolve the checkout's `lean-toolchain`
pin within three minutes, with one retry after 30 seconds. Only a successful check publishes
the directory and executable path for later steps.

The verification producer packs the Linux x64 installation in a Zstandard archive.
Suite jobs verify the producer's archive hash and the `lean-toolchain` file hash before restoring
executable permissions and links, so they download no release.
[Toolchain distribution](performance/ToolchainDistribution.md) gives the archive command and
reference figures for its size and restore time.

The `tools` job builds the extractor and example assembly, the shared test runner, group runner,
archive helper, proof-cost tool and shared fixtures once per workflow. The multi-assembly,
intrinsic and CLI partitions use the same prepared executables with distinct arguments.
The job also publishes
a framework-dependent ReadyToRun extractor for the runners and checks that both builds emit
byte-identical Lean sources for a sample method. Jobs containing `blockers` or `outlines` keep
the ordinary IL-only build because they extract methods from the extractor itself. Other jobs
start with the precompiled tool to reduce repeated JIT compilation. The publish step also asks
crossgen2 to compile the framework generics and small framework methods that the extractor uses
into its own images; plain ReadyToRun leaves many of them to the JIT. The runtime discards code
that inlined a framework method whose IL differs from the one it loaded, and the JIT compiles that
code instead. The SDK does not rebuild existing images when these options change, so delete
`Extractor/obj/Release` before a local comparison. Each extraction records the digest of the
executable that produced it.

Before running any prepared program, `scripts/VerificationWorkflow.cs` checks the checksum file
against the producer job's SHA256 output. It recomputes the list from an isolated download
under the runner's temporary directory. Any changed, missing, additional or linked file fails
the check. Only then does the worker move the extractor, example binaries and fixtures into
the checkout and select the extractor build. The archive helper reports authentication, extraction and publication
time separately. The worker checks the fixture manifest and compiled outputs before reuse.
A source, SDK or runtime change falls back to a local build, and
assembly mutation tests rebuild their changed inputs. The
[coverage page](VALIDATION-COVERAGE.md#preparation-and-shared-infrastructure) describes the
fixture identity.

Parallel fixtures share the checkout package under `.lake/leancil-checkout`. The harness
publishes its Lake manifest and configuration before starting the checks. The manifest names
the local framework package by relative path.

When a file-based fixture exits on an unhandled exception, it reports the original error
and attempts to delete its private library, session and proof working directories. Published
cache entries and supplied libraries stay in place. A locked directory or a process killed
before it reports the error can leave temporary files behind.

## Suite and fixture timings

The group runner writes `verification-suites.json` after each suite. Each entry gives the suite,
`startedAtUtc`, `exitCode` and `durationSeconds`. Wall time covers preparation, execution and log
collection, including failures. A process that could not start has a null exit code. A job stopped
during a suite retains its earlier entries.

The `stage-timings.json` report for each job and the combined `all-stage-timings.json` report
include the following measurements. The Markdown reports and job summaries give the same counts
and timings.

| Field | Interpretation |
| --- | --- |
| `suiteGroups` | Each group's results and the path to its run file. A missing duration means the runner supplied no wall time. |
| `fixtures` | Each scheduled file-based fixture, its decision, `lookupSeconds`, any separate `buildSeconds` and the trace file and line. |
| `fixtureCounts` | Counts and accumulated lookup and build seconds per suite and artifact. |
| `stages`, `records` | Inclusive stage totals and individual events, including nested commands. |

The `artifact` column identifies each attempt by its download directory. A dot denotes results
from the current job or the root of a local report. A `shared` decision uses an authenticated
fixture. A `source` decision schedules a separate `dotnet build`. An `inline` decision builds
from source within `dotnet run`, which measures the build and execution together. A `failed`
lookup stops preparation. The counts cover the suite entry script and explicitly scheduled
file-based builds, including concurrent child fixtures. Nested `dotnet run` calls such as the
source diagnostics check, runner validation and intentional mutation builds contribute no
preparation decisions.

`timedBuilds` counts source decisions with a completed build command in the same trace, including
failed builds. Each decision includes retries until that script's next preparation. Missing
commands leave the build time unknown. Lookup time includes the identity
checks and any SDK probe. Both measurements fall within suite wall time, and builds can overlap
each other. Do not add them to wall time or treat shared counts as time saved. Shared fixture
production and transfer run outside the suite.

To summarize downloaded job artifacts, keep each attempt in its own directory under `collected`.
The command reads the available traces and run files independently, so an interrupted job can
still supply completed stages or fixture decisions.

```sh
dotnet run --file scripts/SummarizeVerification.cs -- --root collected \
  --output all-stage-timings.json --markdown all-stage-timings.md
```

### Shared build savings

Each `shared` decision names a program that the `tools` job built once for all suite jobs. The suite
jobs then skip their own builds of it, which saves runner time. The run does not end earlier by the
same amount, because suite jobs wait for `tools`: when `tools` finishes after `prepare`, its fixture
step delays every suite job. [Shared fixture builds](performance/FixtureBuilds.md) gives the builds
avoided, the cost of producing and sharing them, and the commands that reproduce the figures.

## Proof cost

On a pull request the `Proof cost report` job compares the head's measurements with rows published by
`main`. Each source has its own table in the job summary. The preferred baseline is the first
parent of the PR's merge commit. For a PR into `main` the job checks up to ten earlier commits
along the first-parent history, nearest first.

For a PR into another branch, the job checks up to ten ancestors of the base in topological
order. This includes commits merged into the stack, with descendants before their ancestors.
It then checks any of the ten first-parent ancestors it missed. Each commit is checked once.
Only pushes to `main` can supply rows. The job keeps the first compatible rows for each source
and stops when it has rows for every selected source. Each table names the commit used. An
ancestor comparison also names the merge base because it includes intervening changes on the
base branch. For a stacked PR the difference includes earlier PRs in the stack.

### Measures

`scripts/ProofCost.cs measure` builds `scripts/ProofCost.lean` once with the checkout's Lean
toolchain. Each module runs in a fresh process on one thread. CI passes `--jobs auto` to use
the processor count available to .NET. Without `--jobs`, local measurements use half that
count, rounded down with a minimum of one. The report records one row per command and one per module.

| Measure | Meaning | Decides the result |
| --- | --- | --- |
| Heartbeats | Lean's work counter for elaborating and kernel-checking the command, the unit `maxHeartbeats` limits in thousands; reruns agree to within a few dozen | yes |
| Olean bytes | size of the compiled module, every part included; module rows only | yes |
| Kernel heartbeats | the kernel alone rechecking the theorems the command declared | no |
| Proof objects | allocated expression objects in those theorems' proof terms | no |
| Lines | source lines of the command or module | no |
| Elapsed ms | wall time of the command; kernel time is in the JSON report | no |

Elapsed time depends on the runner's load, so it is reported and never fails a job. The
verification suites accept a proof; the frontend certifies no proof. An error in any command
or nested elaboration snapshot makes the module unmeasured; later successful commands cannot
erase it. Expected diagnostics consumed by `#guard_msgs` do not count as errors. Auxiliary
theorems contribute to the declaring command's kernel heartbeats and proof objects.

A row is a declaration by its full name, or an unnamed command such as an `example` by its
keyword and a hash of its source, so rows keep their identity when code around them moves.

### Sources

A source is measured on each tree by the run that verifies it:

- `libraries` is every test library of `lakefile.toml`, with the checkout modules it imports. It
  is compared when the PR changes `CIL/`, `CIL.lean`, `StrictBinding/`, `StrictBinding.lean`, the
  lakefile, the toolchain pin or the Lake manifest.
- A proof suite (`core`, `core-replay`, `core-packages`, `loops`, `outlines`, `outlines-components`) is compared when
  selection chose that suite and the PR changes `CIL/`, `StrictBinding/`, `Extractor/`, `Examples/`
  or a `.lean` file. Its rows are every output directory the suite verified: its
  `Extracted.lean`, its `Symbols.lean` when present, keyed re-export modules imported by the
  proof, and the proof that `verified.json` names, provided the proof is unchanged since.
  Package-local imports are resolved through Lake and measured with the proof; their source bytes
  and package configuration must match its verified inputs. Missing or changed support is
  reported as unmeasured. Each extracted method's instruction equations are one row, named for
  its `cil_instruction_equations` command. A directory is measured only while it holds the report
  of an accepted proof, so a suite that also checks rejected proofs against an extraction verifies
  the accepted one last. A report that is not a certificate a default `verify` accepts, by its
  schema and binding section, leaves its directory unmeasured.

### Row measurement

The head is measured in the jobs that verify it. A `Verify` job that ran a proof
suite measures that suite once it has passed. A suite's rows are the output directories it owns,
which `VerificationSuites.ProofOutputs` declares, so a suite that shares its job with others is
measured alone. Before measuring, the job checks that ownership accounts for everything it
verified: the group runner records when each member started, and an owned directory whose report
another member wrote, or a report a proof suite wrote outside its directories, stops the
measurement of the suites involved. A proof suite that gains an output directory declares it
there.

Measurements retain the actual output paths. When comparing runs, the report omits the
eight-digit hexadecimal run ID on `CertificateReuse` and the 32-digit hexadecimal IDs on
`ConsumerSupportUnion` and `SupportExtractionCache`. The extraction subdirectory and
module name still identify the proof. A comparison fails if either side contains two run
directories for one of these fixtures or if a refused certificate prevents measurement of
an output measured at the base. For a local comparison, measure each run in a separate
artifacts directory.

The job containing the shortest selected suite also measures `libraries`, which needs
only the certified library. The profiler queues independent imports together, measures each
checkout module once and waits for its imports before compiling it. The worker limit applies
to the Lean processes. A failed measurement leaves its source without rows. A PR that
compares that source fails the comparison.

A run measures only its own tree. A push to `main` measures every source, and its `Proof cost` job
gathers the sources that hold rows into one artifact and logs its digest; the artifact omits a
suite that failed on `main` or left no rows and holds the rows of the suites that passed. Each
candidate must come from a push of that commit on `main`, with the same producer checks as
certified library reuse without replay. The file must match the digest logged by the publishing
job. Its schema, measurer and commit must match the comparison. The measurer includes
`scripts/ProofCost.lean`, `scripts/ProofCost/ProofProfiler.cs`, `scripts/ProofCost/ProofCostReport.cs`,
the shared helpers under `scripts/Verification/`, the row schema and the two workflow steps
that measure.

### Comparison

The report waits for the suites. On a pull request it downloads the head's
rows and the published rows and compares every source before it fails for any of them.

| Case | Result |
| --- | --- |
| A row's heartbeats grow by more than 5% and by more than 50,000 | fails |
| A module's olean grows by more than 5% and by more than 4,096 bytes | fails |
| A proof measured at the base cannot be measured at the head | fails |
| A selected source has missing or empty head rows | fails |
| Smaller changes, improvements, and added, removed, renamed or edited-unnamed rows | reported only |
| No compatible rows for a source in the search | neutral `Proof cost` check naming the missing sources, unless a comparison failed |

Both conditions of a threshold must hold, so a small proof that grows by 5% and a large module
that grows by a small share both pass. The thresholds lie above rerun noise: reruns of one tree
differ by a few dozen heartbeats in millions and in no olean byte
([measurements](performance/ProofCost.md)). A module's totals decide only while the module holds
the same rows at the base and the head.

A push still running or cancelled, a changed measurer, or a stacked PR based on another branch
can leave a source without compatible rows. The report marks those sources **not compared**.
It never builds a second tree. A measured regression still fails the report even if another
source lacks a baseline.

When only baselines are missing, the report appends `-uncompared-<sources>` to the
`proof-cost-<attempt>` artifact name. After verification finishes, `proof-cost-status.yml`
reads the artifact names for that attempt and posts a neutral `Proof cost` check on the PR
head. Its title lists the missing sources. This workflow runs from the default branch so fork
PRs can receive a check without granting write access to PR code. It never downloads the
artifacts or checks out the PR.

The report is independent of `Build and verify`, so a regression shows as a
failed check on the PR without blocking a merge the reviewer has accepted. A manual run of the
workflow on a commit `main` has published compares that tree with `main`'s rows for it, which
reports the measurement noise between two runs.

### Accepting an increase

Accept an increase that is worth its cost by adding it to `scripts/ProofCost/proof-cost-accepted.json` in
the same PR. The summary prints the entry: the row, the measure, the base and head values and a
reason to fill in. An entry applies only to that base value and up to that head value, each with
1,000 heartbeats of allowance for the difference between reruns, so it does not cover later growth;
entries that no source of the run matched are listed for removal and never fail.

### Other producers and local runs

Another producer adds rows by writing the same JSON and passing its file as a further `--base` or
`--head` of `compare`: a row is a group, a name, a kind and named integer measures. Measures other
than the ones above are reported in their own table and never fail. The job uploads the head's
rows, the published rows and each source's comparison as `proof-cost`. Run
`dotnet run --file scripts/TestProofCost.cs` to test the comparison rules;
[validation](VALIDATION.md#proof-cost) shows a local comparison.

## Comparing example statements

With the checkout's Lean library built, run
`dotnet run --file scripts/CompareExampleStatements.cs -- origin/main HEAD` to review changes in
`Examples/Proofs` from the merge base to the head commit. For a stacked PR, use its parent branch
in place of `origin/main`. This is a manual review command.

Lean parses each revision with the checkout's syntax. The report gives the old and new theorem
signatures and lists possible added premises, including implicit and instance binders, section
variables, local `include` commands, removed `omit` directives, bounded quantifiers and implications.
It includes unused section variables and arrows nested in types. A renamed theorem appears as a
deletion and an addition. Reformatting a premise can make it appear new. If parsing fails or
several declarations have the same qualified name, inspect the source diff printed for that file.

The comparison covers explicit `theorem` declarations. Review changes to other declarations,
macro-generated statements, implicit arguments created during elaboration and definitions
referenced by a statement separately. The `docs` suite checks the parser and comparison
against sample statements and the pool example.

## Documentation checks

The README, `docs/` and `skills/` are checked in two places: a static check that every PR runs,
and the `docs` suite.

### Static check

Selection runs `dotnet run --file scripts/CheckDocReferences.cs`, which needs no Lean:

- Every relative link, and every link to a file of this repository on GitHub, must resolve, an
  anchor into a Markdown file must name one of its headings, and
  every backticked path under `CIL/`, `Examples/`, `scripts/` or `docs/` must exist with exactly
  that spelling, as a case-sensitive file system resolves it. Build outputs under `bin/` or `obj/`
  are not paths.
- A link whose text is one code span and whose target is a `.lean` or `.cs` file must name
  something that file contains: a Lean declaration, a declared C# type or member, or a quoted
  string literal such as a test mutation name. A label may also be the file's own path. A link
  whose text names a `.lean` or `.cs` line, or whose target has a `#L` line anchor, fails: cite
  code by name, not by line number.
- The [verification guarantees](SOUNDNESS-BOUNDARIES.md) must include each required owner,
  its scope, assumptions and an evidence link. The ordinary translation certificate has a
  fixed evidence scope. Each case of the listed instruction, runtime, memory, intrinsic and
  feature families must have one classification. Reviewers check that these classifications
  and the linked claims still follow from the implementation when behavior changes.
  Register new operation modules in [`SoundnessInventory`](../scripts/CI/SoundnessInventory.cs).
- Every `bind_*` and `cil_*` command, tactic or attribute named in prose or in an unelaborated
  block must be declared under `CIL/`.
- Every line of a Lean block, excerpts included, fits in 100 characters, the limit of the
  library's own Lean. An excerpt copies whole lines of its source, so a wide excerpt is
  fixed by wrapping its source.
- What a document may cite depends on its audience. Documents are for users unless they declare
  `<!-- audience: maintainers -->` below their title; maintainers documents describe how LeanCIL
  itself is built, validated and audited (the `VALIDATION*`, `SOUNDNESS-*` detail pages, this page,
  compiler coverage, performance and evidence records). The tool ships `CIL/`, and `Examples/` holds
  complete proofs that the `core` suite verifies end to end; `Tests/` is the repository's own
  regression fixtures, which users cannot import or run. A user document therefore cites no
  `Tests/` path, `Tests.*` module or excerpt of one; it cites an example, states the API in a
  checked snippet, or links the maintainers document that describes the evidence.
- The [suite table](VALIDATION.md#suites) lists each suite `scripts/Test.cs` accepts exactly
  once, as registered in `scripts/CI/VerificationSuites.cs` and `scripts/CI/ExportVerificationSuites.cs`.
- No `simp`, `simp only`, `simpa`, `simp_all` or `dsimp` list of an example under
  `Examples/Proofs`, or of a Lean block that is not an excerpt, names one of the interpreter's own
  functions: `step`, `run`, `invoke`, `pureArity`, `scalars`, `instructionStep`,
  `staticInstruction`, `checkedIntrinsic`, `checkedValue`, `numericValue`, `checkedAt`,
  `formValue`, `storeValue`, `instruction`, `memoryInstruction`, `otherMemoryInstruction`,
  `observerCount`, `unspecifiedOperands`, `hasUnspecified`, the runtime model runner `runModel`
  and its helpers `observedCall`, `intrinsicCall`, `featureCall`, `referenceCompareCall`,
  `referenceSubtractCall`, `typedTransferCall` and `skipInitCall`, or the monad plumbing
  `Except.mapError`, `Bind.bind`, `Except.bind`, `Pure.pure` or `Except.pure`, by any suffix of its
  full name. Such a proof runs the method by unfolding the interpreter; step with
  `cil_checked_steps` and pass a fact about the operation instead. A name the block binds with
  `have` is a hypothesis.
- Every theorem of an example under `Examples/Proofs` has a `#print axioms` line in its file.
- The consumer proof fixture imports only `CIL`, uses no interpreter dispatch or value-check
  implementation helpers, and prints every theorem's axioms. Its elaboration in `core` checks
  named call evidence and the goal forms described by the
  [public proof surface](PROOFS.md#public-proof-surface).
- A document declares at most one audience, `users` or `maintainers`, and closes every code
  fence. A Lean block's info string starts with exactly `lean`; another spelling of it fails.
- No file that git tracks with the extension `.lean`, `.cs`, `.md`, `.toml`, `.json`, `.yml`,
  `.txt`, `.tsv` or `.csv` holds a byte below 0x20 other than tab, line feed and carriage return;
  the failure names the file, line and byte. A shell that expands a backtick escape writes such a
  byte into a docstring, and git then treats the file as binary.
- No such file holds a character above ASCII that shows nothing, shows as a space or reorders the
  text around it: a format character such as a zero-width space, a byte order mark or a
  bidirectional override, a line or paragraph separator, a space other than U+0020, or a control
  character. The failure names the file, line and code point. A diff does not show such a
  character, so source spells it as an escape such as `\u200B`.

### Lean blocks

Every fenced Lean block is elaborated unless its info string says why not:

| Info string | Check |
| --- | --- |
| `lean` | Elaborated by the `docs` suite against the current library with exactly the block's own imports, as if it were a file of its own: nothing is imported or opened implicitly, so a block starts with `import CIL` or the modules it needs. Imports must name library modules; a block that needs `Extracted` fails until it is marked. |
| `lean excerpt PATH` | The block must be a contiguous range of whole lines of `PATH`, which may be dedented as a block; `PATH` is a file the suites verify, such as an example under `Examples/Proofs`. |
| `lean extracted` | Code that needs a generated `Extracted` module. Its imports and commands are checked statically and its `CIL.` names by the `docs` suite. |
| `lean illustrative` | A shape rather than code to run, checked like `extracted`. |

Any other info string fails. Prefer an elaborated block, then an excerpt of a verified example;
`extracted` and `illustrative` blocks can become wrong in ways only a reader notices. Never mark
a block to hide an error.

### The docs suite

The `docs` suite (`Tests/DocSnippets.cs`) needs the certified library. It writes the elaborated
blocks into one Lean file per distinct import set, so a block can use only the modules it
imports, and the names cited outside elaborated code into a file that imports every library
module; the files elaborate concurrently. Names are probed by these rules:

- A `CIL.`-rooted name in prose or in an unelaborated block must be a declaration or namespace as
  written, unless it is a module path.
- A code span in prose that is wholly a `bind_*` or `cil_*` word must start a tactic, command or
  other syntax, or be an attribute, of the library.
- A code span in prose that is wholly a snake_case word, possibly with a camelCase head that may end in `?` or `!` (`invoke_loop_induction`, `writeIndexed_readback`, `decodedProgram?_eq_some`), or a dotted name whose first component is capitalised (`LoopFrame.store_field`), must be a declaration, namespace, syntax or attribute of the environment, or the suffix of a declaration or namespace of a `CIL` module. A dotted name whose part before the last component is no namespace, such as `X86.Aes.Encrypt`, is .NET's and not probed. Names rooted at `Extracted`, `ExtractedSymbols`, `Examples`, `Tests` or `System`, file names, and .NET accessor names such as `get_Item`, which capitalise after the underscore, are not probed either. Cite a generated declaration under its root, as in `Extracted.runtimeRows_eq`. A lowercase dotted span such as `entry.memory` or `ldind.i` is a term or an opcode, not a name.
- A name that a Lean block of the documentation declares, or binds with `have`, needs no probe; in
  a maintainers document neither does a name declared under `Tests/`, which its own suite checks.

Each diagnostic, warning or `sorryAx` is reported at the document line it came from. The suite then
checks that an `invoke` statement whose result is not an `Except`, a removed or renamed name, a
removed tactic and a block using a module it does not import each fail at their own lines, while
the current forms and names outside the library pass.

### Documented commands

Documented commands and their output are checked the same way. A block is part of its document's
walkthrough when its info string marks it:

| Info string | Check |
| --- | --- |
| `sh run` | The `docs` suite runs each line as a command, in document order, and each must exit with `0`. Only `leancil` and `dotnet build Examples/...` commands are run; other commands stay in an unmarked `sh` block. |
| `sh run fails` | As `sh run`, except that the last command must exit with a failure. |
| `text stdout` | The whole standard output of the last command run above it. A line `...` stands for any run of lines. |
| `text stderr` | Lines that the standard error of that command holds in a row, such as the start of a diagnostic. |
| `csharp edit PATH` | Each line replaces the one line of `PATH`, a file under `Examples/`, that declares the same expression-bodied member; the commands after it run on the edited file. |

Any other word after `sh`, `text` or `csharp` fails, as does a command the suite does not run, a
`sh run` block with no command, an output block with no command above it and an edit that names
no single line;
`scripts/CheckDocReferences.cs` checks these on every PR. The suite runs each document's commands
from a copy of the example sources they name, with `leancil` being the tool built from the
checkout, so an edit never touches the checkout and a path prints as in the document. Before
comparing, it replaces each SHA-256 and each `line:column` after a `.lean` or `.cs` file name on
both sides, since those vary with the machine or an unrelated edit. A documented line the tool
does not print, a printed line the document lacks and a command that exits otherwise than marked
each fail at the document line. The suite then replays the getting-started walkthrough with a
label the tool does not print, a line removed and an altered error line, and requires each to
fail at its line. A change to a tool source or to an example file a `sh run` block names selects
the suite.

Run the `docs` suite locally with `dotnet run --file scripts/Test.cs -- --suite docs`;
`scripts/TestCheckDocReferences.cs` tests the static rules and the output comparison.

Separately, the `Countdown` case of the `outlines` suite fails unless the first
`lean extracted` block of `docs/CLI.md` that starts by importing an extraction is, byte for byte,
the generated `Countdown` proof outline.

## Other workflows

The ARM64 hardware workflow runs only `Tests/AesHardware.cs`, `Tests/Sha3Hardware.cs` and the
runtime probe on a macOS Apple silicon runner, for changes to the AES or SHA3 model, their hardware
checks, the probe or the macOS evidence. The hardware checks compare the runner's AESE and AESMC,
and its EOR3, BCAX, RAX1 and XAR, the last at every rotation, with the Lean model; the probe then
validates the runner's runtime groups against the [profile constraints](RUNTIME-PROFILES.md) and
uploads the observation. The x64 suites check x86 AESENC and skip the SHA3 comparison.

The ARM64 AdvSimd workflow runs `Tests/AdvSimdHardware.cs` on a macOS Apple silicon runner when the models or that check change.
It compares ZIP1, ZIP2, XTN, UMULL, `GetLower`, two-half `Vector128.Create` and the defined lane of `ToVector128Unsafe` with Lean.
The x64 suites check lane order and the full unsigned products independently of the ARM64 host.

The self-admission Lean check workflow (`.github/workflows/self-admission.yml`) runs weekly and on
manual dispatch across six parallel shards. Each shard prepares the certified `CIL` library, builds
the extractor in `Release` and runs
`dotnet run --file Tests/SelfAdmission.cs -- --lean-check --shard <n>/6`, failing when Lean refuses
any method the extractor admits and reporting refused methods and diagnostics in the job summary
and uploaded `artifacts/SelfAdmission/` files.

## Maintenance and releases

The hosted maintenance jobs use `actions/setup-dotnet` to make the SDK version from `global.json`
available. They run the C# in the trusted workflow from runner temporary storage without a
checkout or artifact download. In that directory, `dotnet` can select a newer installed SDK.
The jobs need the Actions token, HTTPS access to GitHub and, when the SDK is missing, access to
Microsoft's .NET download hosts.

- `cache-cleanup.yml` has Actions write and pull request read access. It runs after pushes to
  `main`, hourly and on manual dispatch. Each sweep checks the current state of each PR with
  merge-ref caches. It removes all of a closed PR's caches for that ref and any open PR cache
  unused for more than 24 hours. PRs closed without a push to `main`, including merges
  into another branch, wait for the next sweep.
- `proof-cost-status.yml` has Actions read and checks write access. It uses the triggering
  verification run and attempt to post the [neutral check](#proof-cost) on the PR head.

The certified library release workflow (`.github/workflows/release-library.yml`) runs on pushes to
`main`, `v*` tags and manual dispatch. Each new push to `main` cancels an older release run on
that branch. Reruns cannot cancel an active build. Manual branch checks run separately, and
pushes and manual runs on the same version tag share a queue.

A main push checks the GitHub release for its [source key](performance/LibraryDistribution.md)
when planning and again before publication. It skips the remaining work only when GitHub
lists the tool package for the planned version, a descriptor for each platform and a library
archive for each platform as uploaded. Each archive name must include the runtime and a
64-character lowercase hexadecimal library key. This check uses filenames and upload states
only. It does not download the assets or compare archive contents with descriptors. A repair
leaves a missing or unfinished upload until last so a later push can detect an interruption.

When a build is needed, each platform installs the pinned Lean toolchain, certifies `CIL`
and `StrictBinding`, packages the library and verifies the roundtrip with
`Tests/LibraryRelease.cs`. For every platform, `PackageCertifiedLibrary.cs --workflow`
checks the checkout against the triggering commit. Its schema 2 descriptor names the commit,
framework source key, Lean toolchain, workflow ref, workflow commit, triggering event and
run ID. A rerun retains the run ID, so it can include successful jobs from an earlier attempt.

Before packing and again before publishing, `scripts/ReleaseWorkflow.cs` checks all three
descriptors against the producing run and verifies the archive sizes and digests. After packing
and again before publication, it checks the tool's filename, package ID and version against the
plan. The NuGet repository commit and Lean pin must match the descriptors. The `verification`
directory beside `Nethermind.LeanCIL.dll` must contain exactly those three descriptors, byte for
byte. Manual runs also check the packed workflow bundle.

A manual run on a branch uploads only the workflow bundle and platform artifacts. The release
step uses a contents write token only on a release tag or a push to `main`. New releases stay in
draft until all uploads succeed. An interrupted run can resume the workflow's draft. Uploads
to an existing maintainer draft leave it unpublished. Reruns keep identical and unrelated
assets, retry transient failures and replace incomplete uploads.
Run `dotnet run --file scripts/TestMaintenance.cs` and
`dotnet run --file scripts/TestReleasePublication.cs` to check the operations with simulated
GitHub responses. These tests use no credentials.

Downstream libraries check their own compatibility with LeanCIL in their own CI, pinning a
LeanCIL revision and advancing it through a reviewed change; LeanCIL's checks build no consumer.
