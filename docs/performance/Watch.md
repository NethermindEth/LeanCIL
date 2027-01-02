# Watch measurements

Use `scripts/MeasureWatch.cs` to measure a pinned consumer with two proofs that import
one helper. Each proof checks a different scalar method. The first method adds its input
to itself a configurable number of times. The second method contains two additions.

Run these commands from a clean checkout with the pinned Lean toolchain and .NET SDK.

```sh
dotnet build Extractor -c Release
dotnet run --file scripts/PrepareLibrary.cs -- .work/library
```

Set `LEANCIL_CERTIFIED_LIBRARY` to the absolute path of `.work/library`. Set
`LEANCIL_CERTIFIED_LIBRARY_SHA256` to the manifest digest printed by the producer.
Set `LEAN_NUM_THREADS` to a fixed count, for example `4`. Use a fresh output directory
for every run and run one measurement at a time.

```sh
dotnet run --file scripts/MeasureWatch.cs -c Release -- .work/short Extractor/bin/Nethermind.LeanCIL.dll . 1
dotnet run --file scripts/MeasureWatch.cs -c Release -- .work/long Extractor/bin/Nethermind.LeanCIL.dll . 32
```

The script records the CLI digest and pins the consumer dependency to the checkout's
`HEAD`. It creates a new project, consumer package, temporary directory and success cache
under each output directory. Setup includes the initial C# build and both editor extractions.
The first verification uses `watch --once`. The unchanged run starts a live watcher, and the
remaining edits use that same process.

| Edit | Selections prepared | Proofs rechecked |
| --- | ---: | ---: |
| First verification | 2 | 2 |
| Unchanged run in a new process | 2 | 0 |
| First proof only | 0 | 1 |
| Shared helper | 0 | 2 |
| First method body | 1 | 1 |
| Unrelated method body | 0 | 0 |

The last workload saves the helper three times after a verification invalidates an earlier
certificate. Each superseded attempt must report stale proofs and clear their certificates.
The settled result must cover the latest edit. The amount of work completed before the
first overlapping save depends on scheduling.

## Reading the output

- `timings.jsonl` starts with the environment, input revision, CLI digest and setup time.
  Each subsequent line describes one attempt. Use `fromLatestSaveMs` for the complete
  cycle and the per-proof certificate write times for publication latency. A retained
  certificate has no new publication time. Provisional progress can precede the final
  check for intervening edits.
- `cycles.jsonl` contains the full cycle reports and progress. A certificate kept for
  an unchanged method retains its original assembly digest even after a rebuild.
  A result with `cachedFailures` reuses diagnostics from an earlier check. The
  `refreshed` list includes repaired editor outputs, so count rechecked proofs using
  `rechecked`. See [watch results](../CONSUMERS.md#watch) for the reuse conditions.
- `traces/` contains stage records and command transcripts. Count proof builds and
  consumer kernel replays separately from child verification processes. An in-process
  session can produce two certificates without starting a child `verify` command.
- The script counts observable editor scratch directories and proof manifest writes.
  A private manifest copy does not imply a second extraction. The memory figure covers
  the watcher process only, excluding child processes. The compiled size covers the
  editor's generated module when available.

Keep the JSON lines and any transcripts needed for analysis. The output directory can
then be removed. Remove the separate certified library when no other runs use it.
