# Verify a consumer in GitHub Actions

Use the [reusable workflow](../.github/workflows/consumer.yml) on GitHub.com with a
[proof package](CONSUMERS.md#consumer-proof-packages) and either a
[C# project declaring proofs](CONSUMERS.md#project-proof-items) or a
[gate manifest](CONSUMERS.md#run-a-manifest). Commit the package's `lean-toolchain`
and `lake-manifest.json`. Pin the workflow and the package's `leancil` dependency to the
same commit.

## Caller workflow

Save this as `.github/workflows/contracts.yml`. Replace `LEANCIL_COMMIT` with the full SHA
of a release or commit containing the workflow. This example assumes a catalog in
`leancil.gates.json` with `proofRoot` set to `Proofs` and `build` entries for its DLLs.
Set `"Configuration": "Release"` in each project's `properties`, as in the
[example catalog](../Examples/Gates/leancil.gates.json). All variants inherit that setting
unless they override it.

```yaml
name: Verify contracts
on:
  pull_request:
  push:
    branches: [main]

permissions:
  contents: read
  actions: read

jobs:
  contracts:
    uses: NethermindEth/LeanCIL/.github/workflows/consumer.yml@LEANCIL_COMMIT
    with:
      manifest: leancil.gates.json
      groups: 8
      max-parallel: 4
      group-timeout: 90
      proof-root: Proofs
```

For a project with [`LeanCILProof` items](CONSUMERS.md#project-proof-items), use the project
path as `manifest`. For example, if `src/Library.csproj` declares `Include="Proofs/Add.lean"`
and the Lake package is in `src/Proofs`, use these inputs in the same caller workflow.

```yaml
    with:
      manifest: src/Library.csproj
      proof-root: src/Proofs
```

The workflow plans, verifies and collects the project's scalar production rows directly.
Each group builds the project in Release. Use `only` to select items by their `Name` attribute.
For a multi-target project, set `framework` to `net11.0`. The plan carries that choice to
every group and to the results check.

Require **Require verified contracts** in branch protection. The workflow cancels superseded
runs of this workflow and manifest on the same ref. Rerun **all jobs** to start a new attempt.
The final check accepts results only from the current attempt. Use one invocation per caller
workflow run, listing additional catalogs in `regressions`.

Each worker starts in a clean checkout. Once it authenticates the library, it runs
`lake env lean --version` in `proof-root` to resolve the package's pinned Git dependencies.
The catalog's `build` entries build the assemblies. This setup needs no C# hook.

Within a worker's group of rows, entries with the same project path and MSBuild properties
share one build. LeanCIL clears only the requested assemblies from its private output directory
before building. Each row uses the `assembly` filename from its project entry. If the build omits
a file, only the rows requesting that file fail. A failed build fails all rows that share it.

Set `proof-root` relative to the checkout. Use `.` for a package at the checkout root.
The catalog's `proofRoot` is relative to the catalog file. For example, with a manifest in
`verification/leancil.gates.json` and `"proofRoot": "Proofs"`, set
`proof-root: verification/Proofs`. Commit the Lake configuration, a matching `lean-toolchain`
and a `lake-manifest.json` with full Git revisions. The worker requires the `leancil` revision
to equal the called workflow commit. A failed command or any change to those files during
resolution stops the worker before the optional build hook.

For prebuilt DLLs, use `build` to run a trusted C# file in the consumer repository. For example,
it can run `dotnet build MyLibrary.csproj -c Release` and propagate a nonzero exit code.
If a hook already resolves dependencies or prepares multiple packages, omit `proof-root`.
The workflow uses `dotnet run --file` with the verifier's
SDK. It sets the program's working directory to the consumer root. The only argument is
`before-plan`, `build` or `after-group`. Paths may contain spaces. Absolute paths, parent
traversal and links are rejected. A hook that starts a second `dotnet` command there should
ensure the consumer's SDK is installed.

Keep hook files outside project directories. If a project at the repository root includes
all C# files by default, add `<Compile Remove="verification/**/*.cs" />` to an `ItemGroup`
in that project so its library build excludes the hook programs.

Lake configuration and hooks run with the same privileges as any other PR build.
Use isolated runners and keep secrets out of the build. Never run this workflow on
[pull_request_target](https://docs.github.com/en/actions/reference/workflows-and-actions/events-that-trigger-workflows#pull_request_target).
The workflow uses read permissions compatible with fork pull requests. Both checkouts disable
credential persistence. The workflow does not pass a GitHub token to the build or verifier.

## Inputs and results

| Input | Meaning |
| --- | --- |
| `manifest` | Path relative to the caller checkout. Defaults to `leancil.gates.json`. |
| `framework` | Target framework of the primary C# project. Use `net11.0` for a multi-target project. Omit for a JSON manifest. |
| `regressions` | Additional manifest paths, one per line. Each has its own plan. |
| `only` | Optional `--only` prefixes, one per line, for the primary manifest. Empty selects all rows. |
| `changed` | Set to `true` to apply each catalog's [changed-file selection](CONSUMERS.md#run-a-proof-catalog) on pull requests. Default `false`. |
| `before-plan` | C# file to run before planning a pull request with `changed: true`. Defaults to empty. |
| `revision` | Optional extra assertion that the called workflow commit equals this full SHA. |
| `max-parallel` | Concurrent workers across all catalogs and the optional audit. Integer from 1 to 256, default 2. |
| `groups` | Maximum groups per catalog, up to 256. Omit or set to 0 to use `max-parallel`. The combined matrix including the audit must fit 256 jobs. |
| `group-timeout` | Positive integer minutes per worker, including setup, build, upload and `after-group`. Default 60. |
| `runners` | JSON array of Linux x64 labels, default `["ubuntu-26.04"]`. Setup needs Git on PATH. Composite steps use sh to launch dotnet. The pinned SDK downloads and checks elan, which installs the Lean release named in `lean-toolchain`. |
| `proof-root` | Directory of one pinned Lake package relative to the caller checkout. Empty skips dependency resolution. |
| `build` | C# file to run once per worker after optional package resolution. Defaults to empty. |
| `after-group` | C# file to run after each successful group. Defaults to empty. |
| `costs` | Directory in the caller checkout containing a previous result's `costs` files in the same manifest order. |
| `audit-project`, `audit-module` | Set both to run [a supporting-library audit](CONSUMERS.md#library-audits). |
| `audit-prefixes` | Theorem namespace prefixes, one per line. Defaults to the module name. Each prefix must match at least one theorem. |
| `fresh` | Set to `true` to force [fresh consumer replay](CLI.md#verify) without proof or support cache hits. |
| `reuse` | Set to `true` on both producers and receivers to reuse certified inputs from earlier successful pushes to `main`. Default `false`. |

The example plans up to eight groups per catalog and runs at most four workers at once.
Each worker has 90 minutes. A catalog with fewer gate and profile pairs produces fewer groups.

When the module and theorem namespaces differ, set the prefixes explicitly in the workflow
or `run-shard` inputs. For example, a package under `Proofs` can expose two theorem namespaces
through one module.

```yaml
      audit-project: Proofs
      audit-module: UInt256
      audit-prefixes: |
        UInt256Model
        UInt256Proof
```

Use `after-group` to check the built assemblies and extracted outputs on the same worker.
It runs with the same privileges as `build`. The supporting audit skips this step. For example,
a project can run a native witness script on the rejected variants in this group's results.

```yaml
      after-group: verification/NativeWitness.cs
```

Read `Environment.GetEnvironmentVariable("LEANCIL_RESULTS")` for the absolute path to
this group's `results.json`. Each row's `output`
points to the extraction directory. Resolve `assemblyPath` in its `identity.json` relative
to that directory. The worker uploads the results before running the check. A nonzero exit
or a change to the results file fails the worker and the required check. The final report
uses the uploaded copy. The [workflow fixture](../scripts/ConsumerFixture.cs) checks the
rejected assembly against its recorded digest using only .NET.

The job summary gives each selected row's verdict and elapsed seconds. A deliberately incorrect
variant must meet the catalog's [refutation requirements](CONSUMERS.md#run-a-proof-catalog) to
earn `rejected`. A missing row, failed verification, skipped or cancelled worker, or failed
support audit fails the check. An unknown `only` prefix always fails planning.

With `changed: true`, the planner passes each changed path from the pull request's merge base
to the head as a separate `--changed` argument. Unrecognized inputs can select no rows.
Include the caller workflow that pins LeanCIL, `lean-toolchain`, `lake-manifest.json`,
`lakefile.toml` or `lakefile.lean`, `global.json` and other shared build or audit inputs
in each manifest's `selection.all`. Use `selection.ignore` for unrelated paths.
Pushes, manual runs and missing, empty or oversized diffs use the full catalog. An explicit
`only` filter still applies to the first manifest.

Selecting by C# source needs the compiled assemblies and symbols. The planner can build
projects named in the manifest. For a manifest with prebuilt `assembly` paths, set
`before-plan` to a C# file such as `verification/BuildAssemblies.cs`.
It runs with the same privileges as `build`, even if the diff ends up selecting no rows.
Workers still need their own `build` step. Missing assemblies can select every row.
List files containing only type or field declarations in `selection.all` for prebuilt
assemblies. Their changes can alter compiled methods without producing a sequence point.

If all catalogs select zero rows from changed files, the workflow skips library preparation,
the workers and the audit. The required check still validates the plans, publishes the results
and reports that no rows were selected. If any catalog selects work, the requested audit runs.

The `results-id` output identifies the merged artifact. Its `results.json` records the caller
revision, matrix outcome, overall verdict and each catalog's selected rows, missing rows, full
results and counts by status. Coverage is for selected rows. The summary, counts and costs
use [the final results check](CONSUMERS.md#plan-jobs) for each catalog. A caller can become
`verified-composed` when a different worker proves its assumption. An unmatched, failed or
duplicate callee cannot discharge an assumption.

Read the top-level `problems` array for workflow failures. Each entry has a `message`, a
one-based `catalog` number and a `group` such as `job-1`. The supporting audit uses catalog
`0` and group `audit`. Fields that do not apply are `null`, for example both identifiers for
a cancelled matrix. Each catalog's own `problems` array contains the CLI's final checks,
including `MISSING` and `FAILED` messages.

A missing or malformed group, a wrong manifest or revision, or a duplicate or out-of-order
row excludes that group from composition and fails the required check. The report retains
other groups' rows and timings. A well-formed failed row keeps its reported status.
The artifact includes `audit.json` when the requested audit supplied a readable result,
even if the audit failed. It also contains `costs/1.json`, `costs/2.json`, etc. in
[planner format](CONSUMERS.md#plan-jobs). Reuse a costs directory by placing it under the caller
checkout and setting `costs` to that path. Timings influence scheduling only.

## Trust and integration

Before either checkout, the workflow installs the SDK pinned in `global.json` and runs a
C# check from the workflow itself with `dotnet run --file`. Each job requires the called
repository and its full commit SHA. The check compares an optional `revision` pin with the
called workflow's commit before giving the repository and commit to the verifier checkout.
A supplied library needs both positive decimal IDs and both lowercase SHA256 digests.
An incomplete set fails before consumer code can run.

The workflow checks out its own [job workflow revision](https://docs.github.com/en/actions/reference/workflows-and-actions/contexts#job-context)
separately from the caller, installs the pinned toolchain, and builds the matching verifier.
This needs GitHub.com. GitHub Enterprise Server lacks these job fields. A local
`./.github/workflows/consumer.yml` call uses the caller's commit. Across repositories, use
the public LeanCIL repository so the caller's token needs no access to another private repository.
It prepares and kernel-replays a certified library once. Each worker verifies the archive
SHA-256 before unpacking and the manifest SHA-256 before running the consumer build.
The verifier checks the certified files and their source binding. A bad library in the
current run fails the worker before the consumer build.

With `reuse: true`, the planner looks at the five latest successful pushes to `main` of the
same caller workflow in this repository. It takes the latest matching library and the latest
matching set of support files independently. Each comes from a successful attempt. Pull
request runs cannot supply later runs. The artifact names bind the LeanCIL commit,
toolchain and expected SHA-256 digests. The planner reads those names through GitHub's
[workflow run artifacts API](https://docs.github.com/en/rest/actions/artifacts#list-workflow-run-artifacts).
The planner uses .NET for lookup. Planning and worker jobs use `actions: read`.
Only the lookup and cross-run download steps receive the token for reading prior artifacts.

- The planner authenticates the archive and manifest, checks the files and source identity,
  and kernel-replays the restored library. If lookup, download, authentication or replay fails,
  the planner builds a fresh library in a separate directory. Either path publishes a library
  for the current run.
- Each group can restore [portable consumer support](CONSUMERS.md#portable-support-across-machines)
  from one run. Unavailable or expired inputs fall back to normal verification. The CLI checks
  each supplied manifest against its trusted digest and checks the compiled files it restores.
  A digest mismatch during verification fails the group. `fresh: true` disables support reuse
  while still allowing library replay.

To use an existing trusted producer in the same repository, supply all four of `library-id`
(artifact ID), `library-run` (run ID), `manifest-sha256` and `archive-sha256` as strings from
that job's outputs. The artifact must contain `certified-library.tar.zst`. The pinned .NET SDK
reads the archive directly. Keep the artifact name and digest inputs when switching to that
reader. Never derive the expected digests from the download.
A producer in the current run supplies the library
directly. A producer in another run must be a successful push to this repository's
`main` branch. Its library goes through the same checks and replay as an automatic match.

For a custom pipeline, check out the pinned LeanCIL commit in `leancil/` and invoke its
[setup](../.github/actions/setup/action.yml),
[restore-library](../.github/actions/restore-library/action.yml),
[run-shard](../.github/actions/run-shard/action.yml) and
[require-results](../.github/actions/require-results/action.yml) actions by their local paths.
Setup installs the SDK unless the caller has already installed the pinned version and sets
`sdk-installed: 'true'`. Setup sets `LEANCIL_ROOT`, `LEANCIL_REVISION` and `LEANCIL_TOOL`
for later steps. Pass the
restore destination as `library` and the producer's `manifest-sha256` to `run-shard` for the
worker's own check. The action accepts the same optional `proof-root` and `build` inputs.
To restore support, pass `support` as the download directory and `support-sha256` as the
comma-separated digests from trusted producer metadata. The action exposes the verifier's
`consumer-support-sha256` output when it exports support.
The worker and final actions use
the same `schedule.json` produced by the workflow's planning step. The workflow shows the
artifact names, paths and inputs expected by each action.
