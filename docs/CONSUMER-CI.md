# Verify a consumer in GitHub Actions

Use the [reusable workflow](../.github/workflows/consumer.yml) on GitHub.com with a
[proof package](CONSUMERS.md#consumer-proof-packages) and a
[gate manifest](CONSUMERS.md#run-a-proof-catalog). Commit the package's `lean-toolchain`
and `lake-manifest.json`. Pin the workflow and the package's `leancil` dependency to the
same commit. A project still needs a manifest. C# project discovery is not available.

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
      build: |
        cd Proofs
        lake env lean --version
```

Require **Require verified contracts** in branch protection. The workflow cancels superseded
runs of this workflow and manifest on the same ref. Rerun **all jobs** to start a new attempt.
The final check accepts results only from the current attempt. Use one invocation per caller
workflow run, listing additional catalogs in `regressions`.

Each worker starts in a clean checkout. The `build` script runs in Bash from the consumer root,
after library authentication. Resolve each Lake package's pinned dependencies here. For a gate
using `assembly` instead of `build`, add `dotnet build MyLibrary.csproj -c Release` before
changing directory. Build and proof code runs with the same privileges as any other PR build.
Use isolated runners and keep secrets out of the build. Never run this workflow on
[pull_request_target](https://docs.github.com/en/actions/reference/workflows-and-actions/events-that-trigger-workflows#pull_request_target).
The workflow uses read permissions compatible with fork pull requests. Both checkouts disable
credential persistence. The workflow does not pass a GitHub token to the build or verifier.

## Inputs and results

| Input | Meaning |
| --- | --- |
| `manifest` | Path relative to the caller checkout. Defaults to `leancil.gates.json`. |
| `regressions` | Additional manifest paths, one per line. Each has its own plan. |
| `only` | Optional `--only` prefixes, one per line, for the primary manifest. Empty selects all rows. |
| `revision` | Optional extra assertion that the called workflow commit equals this full SHA. |
| `max-parallel` | Concurrent workers across all catalogs and the optional audit. Integer from 1 to 256, default 2. |
| `groups` | Maximum groups per catalog, up to 256. Omit or set to 0 to use `max-parallel`. The combined matrix including the audit must fit 256 jobs. |
| `group-timeout` | Positive integer minutes per worker, including setup, build and upload. Default 60. |
| `runners` | JSON array of Linux x64 labels, default `["ubuntu-26.04"]`. The runner needs Bash, Git, curl, tar and zstd. |
| `build` | Trusted Bash commands, run once per worker. Defaults to empty. |
| `costs` | Directory in the caller checkout containing a previous result's `costs` files in the same manifest order. |
| `audit-project`, `audit-module` | Set both to run [a supporting-library audit](CONSUMERS.md#library-audits). |
| `audit-prefixes` | Theorem namespace prefixes, one per line. Defaults to the module name. Each prefix must match at least one theorem. |
| `fresh` | Set to `true` to force [fresh consumer replay](CLI.md#verify) without proof or support cache hits. |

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

The job summary gives each selected row's verdict and elapsed seconds. A deliberately incorrect
variant must meet the catalog's [refutation requirements](CONSUMERS.md#run-a-proof-catalog) to
earn `rejected`. A missing row, failed verification, skipped or cancelled worker, or failed
support audit fails the check. An empty catalog selection fails planning.

The `results-id` output identifies the merged artifact. Its `results.json` records the caller
revision, matrix outcome, overall verdict and each catalog's selected rows, missing rows, full
results and counts by status. Coverage is for selected rows. The summary, counts and costs
use [the final results check](CONSUMERS.md#plan-jobs) for each catalog. A caller can become
`verified-composed` when a different worker proves its assumption. An unmatched, failed or
duplicate callee cannot discharge an assumption. The artifact also contains
`audit.json` when requested and `costs/1.json`, `costs/2.json`, etc. in
[planner format](CONSUMERS.md#plan-jobs). Reuse a costs directory by placing it under the caller
checkout and setting `costs` to that path. Timings influence scheduling only.

## Trust and integration

The workflow checks out its own [job workflow revision](https://docs.github.com/en/actions/reference/workflows-and-actions/contexts#job-context)
separately from the caller, installs the pinned toolchain, and builds the matching verifier.
This needs GitHub.com. GitHub Enterprise Server lacks these job fields. A local
`./.github/workflows/consumer.yml` call uses the caller's commit. Across repositories, use
the public LeanCIL repository so the caller's token needs no access to another private repository.
It prepares and kernel-replays a certified library once. Each worker verifies the archive
SHA-256 before unpacking and the manifest SHA-256 before running the consumer build.
The verifier checks the certified files and their source binding. GitHub artifact downloads
fail on digest mismatch. Consumer support exports appear as separate artifacts when available.
Only reuse them with [independently trusted digests](CONSUMERS.md#portable-support-across-machines).

To use an existing trusted producer in the same repository, supply all four of `library-id`
(artifact ID), `library-run` (run ID), `manifest-sha256` and `archive-sha256` as strings from
that job's outputs. The artifact must contain `certified-library.tar.zst`. Never derive the
expected digests from the download. Only the worker requests `actions: read`. It supplies the
token to the download action only for a different run in the caller repository.

For a custom pipeline, check out the pinned LeanCIL commit in `leancil/` and invoke its
[setup](../.github/actions/setup/action.yml),
[restore-library](../.github/actions/restore-library/action.yml),
[run-shard](../.github/actions/run-shard/action.yml) and
[require-results](../.github/actions/require-results/action.yml) actions by their local paths.
Setup sets `LEANCIL_ROOT` and `LEANCIL_TOOL` for later steps. Pass the restore destination as
`library` and the producer's `manifest-sha256` to `run-shard` for the worker's own check.
The worker and final actions use
the same `schedule.json` produced by the workflow's planning step. The workflow shows the
artifact names, paths and inputs expected by each action.
