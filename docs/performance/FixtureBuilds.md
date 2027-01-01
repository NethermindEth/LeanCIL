# Shared fixture builds

<!-- audience: maintainers -->

The `tools` job builds the programs listed in `scripts/PrepareFixtures.cs` once, and the suite jobs
run the compiled assemblies after [authenticating them](../CI.md#toolchain-and-shared-tools). This
page counts the builds that suite jobs do not run and gives the cost of producing and sharing them.

## Reference figures

These figures come from the `main` run 53088602949 of commit `091286c7`, which packs 76 suites into eight
jobs on `ubuntu-26.04`. A job needs to build a program only once, so the second column counts jobs.
The build times come from the `tools` job, which runs the builds concurrently.

| Program | Suite jobs that run it | Build seconds in `tools` |
| --- | ---: | ---: |
| `scripts/Test.cs` | 8 | 7.7 |
| `scripts/RunVerificationGroup.cs` | 8 | 2.8 |
| `scripts/LibraryArchive.cs` | 8 | 5.8 |
| `scripts/ProofCost.cs` | 7 | 6.0 |
| `Tests/ContractExport.cs` | 4 | 18.6 |
| `Tests/ExactIntrinsics.cs` | 3 | 13.1 |
| `Tests/FullImportVerification.cs` | 2 | 8.0 |
| `Tests/MultiAssembly.cs` | 2 | 5.1 |
| `Tests/CliVerification.cs` | 2 | 19.0 |
| `Tests/ModularStaticExports.cs` | 2 | 8.2 |
| `Tests/ProofOutlines.cs` | 1 | 8.1 |

Eleven builds in `tools` replace 47 builds in the suite jobs. At the listed times the 47 builds take
375 seconds of runner time.

Sharing has these costs in the same run:

- The fixture step of `tools` took 34 seconds and the upload of the tools artifact took 3 seconds.
- The eight suite jobs spent 8 seconds in total on downloading that artifact and 35 seconds on the
  step that authenticates it. The jobs need both steps for the extractor as well, and the second
  step compiles its own script.

Charging all of these steps to the fixtures leaves a net saving of 295 seconds of runner time.

### Effect on the end of the run

Suite jobs start when `prepare` and `tools` have both finished. In this run `tools` finished 80
seconds after `prepare`, so the fixture step delayed every suite job by 34 seconds. At the listed
times a suite job avoids between 24 and 65 seconds of builds, and seven of the eight avoid more than
the delay. The run therefore ends at most about half a minute earlier, which is less than the
variation between complete runs.

### Limits of the figures

- A build that runs beside others takes longer than the same build alone, so 375 seconds can
  overstate the saving.
- The first C# build in a job also starts the compiler server. When the shared programs need no
  build, the next build in the job pays that cost. The fixture decisions do not record it.
- Selection and grouping change the second column. A program that one job runs gains nothing from
  sharing, and its build then runs in `tools` instead.

## Measuring

Use `gh` and `jq` with a completed run. The timing artifact is kept for 14 days. `Test.cs`,
`RunVerificationGroup.cs` and `LibraryArchive.cs` run in every suite job. `ProofCost.cs` runs in each
job that has a step whose name starts with `Measure the proof cost of`. The first `jq` command counts the jobs for
the other programs.

```sh
run=53088602949
repo=NethermindEth/LeanCIL
gh run download $run -R $repo -n verification-stage-timings-1 -D timings
jq -r '[.fixtures[] | select(.decision == "shared")
  | {script, job: (.traceFile | split("/")[0])}] | unique | group_by(.script)[]
  | "\(length) \(.[0].script)"' timings/all-stage-timings.json
jq '[.fixtures[] | select(.decision == "shared") | .lookupSeconds] | add' \
  timings/all-stage-timings.json
gh run view $run -R $repo --log | grep -o 'END Building shared fixture .*'
```

List the seconds of the steps that produce, transfer and authenticate the fixtures, then the start
and end of each job:

```sh
gh api "repos/$repo/actions/runs/$run/jobs?per_page=100" --jq '.jobs[] | . as $job | .steps[]
  | select(.conclusion != "skipped" and (.name | test(
      "shared verification fixtures|built tools|extractor and example|prepared exec|proof cost of")))
  | [$job.name, .name, (.completed_at | fromdate) - (.started_at | fromdate)] | @tsv'
gh api "repos/$repo/actions/runs/$run/jobs?per_page=100" \
  --jq '.jobs[] | [.started_at, .completed_at, .name] | @tsv'
```

The repository's `Tests/PreparedFixtures.cs` checks the identity, fallback and tamper rejection that
sharing depends on. The [coverage page](../VALIDATION-COVERAGE.md#prepared-fixtures) lists its cases.
