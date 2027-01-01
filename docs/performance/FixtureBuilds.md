# Shared fixture builds

<!-- audience: maintainers -->

The `tools` job builds the programs listed in `scripts/PrepareFixtures.cs` once, and the suite jobs
run the compiled assemblies after [authenticating them](../CI.md#toolchain-and-shared-tools). This
page counts the builds that suite jobs do not run and gives the cost of producing and sharing them.

## Reference figures

These figures come from the `main` run 53048271672 of commit `e6c98645`, which ran 76 suites in eight
jobs on `ubuntu-26.04`. A job needs to build a program only once, so the second column counts jobs.
The build times come from the `tools` job, which runs the builds concurrently.

| Program | Suite jobs that run it | Build seconds in `tools` |
| --- | ---: | ---: |
| `scripts/Test.cs` | 8 | 5.4 |
| `scripts/RunVerificationGroup.cs` | 8 | 1.8 |
| `scripts/LibraryArchive.cs` | 8 | 5.2 |
| `scripts/ProofCost.cs` | 5 | 5.3 |
| `Tests/ContractExport.cs` | 3 | 7.5 |
| `Tests/FullImportVerification.cs` | 2 | 4.7 |
| `Tests/MultiAssembly.cs` | 2 | 5.9 |
| `Tests/CliVerification.cs` | 2 | 7.9 |
| `Tests/ModularStaticExports.cs` | 1 | 5.7 |
| `Tests/ExactIntrinsics.cs` | 1 | 14.8 |
| `Tests/ProofOutlines.cs` | 1 | 5.8 |

Eleven builds in `tools` replace 41 builds in the suite jobs, which ran none of these builds
themselves. At the listed times the 41 builds take 211.5 seconds of runner time.

Sharing has these costs in the same run:

- The fixture step of `tools` took 20 seconds and the upload of the tools artifact took 3 seconds.
  The fixtures are 5.7 MB of the artifact's 17.6 MB. The extractor and examples are the rest.
- The eight suite jobs spent 14 seconds in total on downloading that artifact and 47 seconds on the
  step that authenticates it. The jobs need both steps for the extractor as well, and the second
  step compiles its own script.
- The 16 `shared` decisions of these jobs took 0.17 seconds in total to check.

Charging all of these steps to the fixtures leaves a saving of 127 seconds of the 13,370 seconds
that the suite jobs ran.

### Effect on the end of the run

Suite jobs start when `prepare` and `tools` have both finished. In this run `tools` finished 37
seconds after `prepare`, so the fixture step delayed every suite job by 20 seconds. The last suite
job to finish runs six of the programs, with 29.9 seconds of build time. The estimated effect is
that the run ended 10 seconds earlier. The same estimate for eight runs from 53010623732 to
53048271672 lies between 3 seconds later and 25 seconds earlier. The suite jobs of those runs
finished between 2,196 and 3,133 seconds after the first job started, so a comparison of complete
runs cannot confirm a difference of this size.

### Limits of the figures

- A build that runs beside others takes longer than the same build alone, so 211.5 seconds can
  overstate the saving.
- The first C# build in a job also starts the compiler server. When the shared programs need no
  build, the next build in the job pays that cost. The fixture decisions do not record it.
- Selection and grouping change the second column. A program that one job runs gains nothing from
  sharing, and its build then runs in `tools` instead.

## Measuring

Use `gh` and `jq` with a completed run. The timing artifact is kept for 14 days. `Test.cs`,
`RunVerificationGroup.cs` and `LibraryArchive.cs` run in every suite job. `ProofCost.cs` runs in each
job that has a step named `Measure the proof cost`. The first `jq` command counts the jobs for
the other programs.

```sh
run=53048271672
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
