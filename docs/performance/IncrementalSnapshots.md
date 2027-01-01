# Incremental snapshots

<!-- audience: maintainers -->

`lean` can save its state after the imports (`--incr-header-save`) or after the whole file
(`--incr-save`) and start a later run from it (`--incr-load`). LeanCIL uses none of these options,
which Lean 4.37.1 marks experimental. This page records what they would save for `leancil verify`,
what they would cost, and what Lean checks before it uses a snapshot.

`verify` does not save snapshots because one run cannot know whether an edit will follow. If every
run that elaborates a proof saved a full snapshot, the first verification of `Add` and `FillWords`
would take 17% and 19% longer, and an edit of `Add` would take 0.2 seconds longer than it does
without snapshots. A header snapshot takes 2.6 seconds to make and saves 0.3 to 0.9 seconds per
edit. A snapshot that is kept from an earlier run pays for itself only when the same proof is
edited again, after one to eight edits.

## Processes that could load a snapshot

A snapshot only helps a `lean` process that elaborates a file. These are the processes that load
the library in one run, with the median and range of seven traced runs in seconds:

| Process | First verification of `Add` | Edited `Add` | First verification of `FillWords` | Edited `FillWords` |
| --- | ---: | ---: | ---: | ---: |
| `lean` on `Extracted.lean` | 1.76 (1.61-2.05) | none | 2.61 (2.33-2.72) | none |
| `lean` on `Proof.lean` | 1.48 (1.30-2.20) | 1.42 (1.31-1.58) | 2.57 (2.37-3.04) | 2.43 (2.40-2.67) |
| `leancil-audit`, kernel replay and audit | 1.96 (1.86-2.12) | 1.99 (1.85-2.20) | 2.48 (2.44-2.66) | 2.50 (2.37-2.66) |
| `lean` printing the statement | 2.92 (2.68-3.07) | 2.63 (2.55-3.08) | 2.83 (2.73-2.89) | 2.79 (2.62-2.89) |
| Whole command | 7.62 (6.96-8.29) | 5.60 (5.22-6.24) | 9.31 (8.99-10.50) | 6.76 (6.42-7.09) |

The replay and audit read compiled modules in `leancil-audit`, which has no snapshot option. They
must not trust a snapshot, because they are the check that does not depend on the elaborator.

Printing the statement runs beside the replay, so a faster display shortens an edit by at most the
time it outlasts the replay: 0.6 seconds for `Add` and 0.3 seconds for `FillWords`. Run alone with
a header snapshot, the display takes 1.2 and 1.3 seconds instead of 2.9 and 3.0.

When the proof cache already holds the result, `verify` starts one `leancil-audit` process and no
elaborating `lean` process. The command takes 3.08 (2.92-3.45) seconds for `Add` and 3.29
(2.93-3.48) seconds for `FillWords`. A snapshot cannot shorten it.

## Time to elaborate a proof

Each figure is the median and range of seven runs, in seconds. Each full snapshot was saved from
the unchanged proof, and each header snapshot from its import lines. In every case the compiled
proof was identical, byte for byte, to the one made without a snapshot.

| Proof and edit | No snapshot | Header snapshot | Full snapshot |
| --- | ---: | ---: | ---: |
| `Add`, unchanged | 1.60 (1.48-1.99) | 0.71 (0.65-0.97) | 0.55 (0.54-0.71) |
| `Add`, edit in the first theorem | 1.58 (1.44-1.86) | 0.77 (0.66-0.90) | 0.73 (0.68-0.81) |
| `Add`, edit in the last theorem | 1.63 (1.46-1.95) | 0.69 (0.63-1.02) | 0.64 (0.56-0.82) |
| `Add`, one import added | 1.57 (1.50-1.81) | 3.33 (3.05-4.33) | 3.13 (2.98-3.27) |
| `FillWords`, unchanged | 2.70 (2.39-3.00) | 2.23 (1.99-2.53) | 0.58 (0.51-0.75) |
| `FillWords`, edit before the first theorem | 2.79 (2.48-2.93) | 2.39 (2.12-2.83) | 2.10 (1.84-2.50) |
| `FillWords`, edit in the last tactic of the first theorem | 2.83 (2.25-2.99) | 2.27 (2.06-2.90) | 0.69 (0.62-1.08) |
| `FillWords`, edit in the last line of the last theorem | 2.75 (2.40-3.92) | 2.32 (2.07-2.47) | 0.65 (0.60-0.82) |
| `FillWords`, one import added | 2.89 (2.47-3.10) | 4.41 (4.09-4.82) | 4.57 (3.92-5.11) |

CPU time of the same runs, in seconds:

| Proof and edit | No snapshot | Header snapshot | Full snapshot |
| --- | ---: | ---: | ---: |
| `Add`, unchanged | 1.47 (1.44-1.67) | 1.02 (0.84-1.05) | 0.88 (0.81-0.97) |
| `Add`, edit in the first theorem | 1.48 (1.44-1.52) | 1.02 (0.94-1.09) | 1.03 (0.97-1.06) |
| `Add`, edit in the last theorem | 1.45 (1.33-1.66) | 0.94 (0.89-1.20) | 1.00 (0.86-1.09) |
| `Add`, one import added | 1.50 (1.33-1.63) | 3.41 (3.28-3.70) | 3.19 (3.14-3.55) |
| `FillWords`, unchanged | 2.66 (2.44-2.77) | 2.70 (2.36-2.73) | 0.88 (0.72-1.06) |
| `FillWords`, edit before the first theorem | 2.73 (2.48-2.84) | 2.70 (2.58-2.78) | 2.30 (2.13-2.44) |
| `FillWords`, edit in the last tactic of the first theorem | 2.69 (2.47-2.80) | 2.59 (2.48-2.83) | 1.02 (0.98-1.06) |
| `FillWords`, edit in the last line of the last theorem | 2.69 (2.41-2.89) | 2.72 (2.56-2.80) | 0.91 (0.86-1.05) |
| `FillWords`, one import added | 2.75 (2.55-2.88) | 4.52 (4.28-4.86) | 4.63 (4.38-4.86) |

- A header snapshot replaces about 1 second of import. LeanCIL's tactics then run more slowly: on
  `FillWords`, Lean's profiler reports 0.74 and 0.79 seconds of interpretation with the snapshot
  and 0.39 and 0.40 seconds without it.
- A full snapshot also reuses the commands before the first change and, inside a theorem, the
  tactics before it. It saves most when the edit is near the end of a long proof.
- When the imports differ from the snapshot's, Lean imports again. The run is 1.5 to 1.8 seconds
  slower than without a snapshot and its peak working set is 1.7 to 1.8 GiB.

A header snapshot of the imports of `Extracted.lean` depends only on the library. It changes the
elaboration of a new extraction from 1.94 (1.80-2.19) to 1.30 (1.24-1.55) seconds for `Add`, and
from 3.00 (2.70-3.79) to 3.33 (2.97-4.01) seconds for `FillWords`.

## Cost of a snapshot

| Measure | `Add` | `FillWords` |
| --- | ---: | ---: |
| Seconds to save a header snapshot from a file of the imports | 2.60 (2.44-2.67) | 2.63 (2.30-3.06) |
| Seconds to elaborate and save a full snapshot | 2.88 (2.83-3.13) | 4.47 (3.99-5.40) |
| Seconds to load a full snapshot, elaborate an edit at the end and save again | 1.75 (1.59-1.92) | 2.02 (1.65-2.48) |
| Seconds to copy a header snapshot and hash the copy | 0.05 (0.05-0.07) | 0.05 (0.05-0.07) |
| Seconds to copy a full snapshot and hash the copy | 0.06 (0.05-0.06) | 0.07 (0.07-0.10) |
| Header snapshot and its dependency list, MB | 26.9 | 27.3 |
| Full snapshot and its dependency list, MB | 31.1 | 37.5 |
| Compiled proof, MB | 0.04 | 0.68 |
| Peak working set without a snapshot, MiB | 380 | 447 |
| Peak working set loading a header snapshot, MiB | 156 | 236 |
| Peak working set loading a full snapshot, MiB | 125 | 138 |
| Peak working set saving a full snapshot, MiB | 538 | 653 |

A snapshot belongs to one extraction, one import list and one set of options, so each proof being
edited needs its own. Saving a header snapshot while elaborating `FillWords` did not finish in any
of five attempts with the default asynchronous elaboration. It finished with `-DElab.async=false`,
and from a file that holds only the imports.

## Effect on a proof edit

These figures subtract the time to copy and hash the snapshot from the elaboration saving, and
compare the result with the traced edits above. They are estimates, since `verify` has no snapshot
path to time.

| Snapshot | Saved per edit of `Add` | Saved per edit of `FillWords` | Edits that recover its cost |
| --- | ---: | ---: | ---: |
| Header, made in its own process | 0.8 to 0.9 s of 5.6 s | 0.3 to 0.5 s of 6.8 s | 3 to 4 for `Add`, 6 to 8 for `FillWords` |
| Full, saved once by the first run | 0.8 to 0.9 s | 0.6 s near the start, 2.0 s near the end | 2 for `Add`, 1 to 3 for `FillWords` |
| Full, saved again by each edit | 0.2 s slower | 0.7 s near the end | never for `Add`, 3 for `FillWords` |

Saving the full snapshot adds 1.3 seconds to the first verification of `Add` and 1.8 seconds to
that of `FillWords`. A run that no edit follows, such as a CI run, never recovers it.

## What Lean checks

Lean compares the import lines with the snapshot's, and rejects compiled modules written by
another Lean version. It leaves the other conditions to the caller:

- It does not check that the extraction is the one the snapshot was made from. With `Add` changed
  to subtract, and the snapshot still naming the old `Extracted.olean`, Lean accepted the addition
  proof and wrote its compiled module. `leanchecker` rejected that module against the new
  extraction. With the new `Extracted.olean` at the path the snapshot names, Lean crashed.
- It does not check the contents of the snapshot. Of seven copies with eight bytes overwritten,
  one crashed Lean, two failed to load and four were accepted without a message.
- It uses the options stored in the snapshot. `-DmaxHeartbeats=10` fails `FillWords` on its own
  and has no effect when a snapshot is loaded.
- On Windows it requires the same path of Lean's shared library, including the case of the drive
  letter, so a snapshot cannot move to a toolchain in another directory.
- It reads the compiled imports from the absolute paths in the snapshot's `.deps` file. A snapshot
  works in another directory after those paths are rewritten. `verify` compiles each request in a
  new directory, so it would have to rewrite the path of `Extracted.olean` every time.
- It runs the initializers of the imported modules again, on top of the saved state. A comment in
  Lean's source says that unusual initializers could then behave differently.
- Three saves of one header gave three different files, so a snapshot cannot be checked by making
  it again.

A sound use would therefore copy the snapshot and its `.deps` file to a private directory, and
hash the copies against an authenticated record. The record would name the SHA-256 of every
compiled import, the toolchain and its path, the import lines and all options. Any difference, a
missing record or a failed load would have to fall back to a run without a snapshot. The kernel
replay and the audit would stay as they are.

## Repeating the measurements

The figures were taken with Lean 4.37.1 on Windows with an AMD Ryzen 9 9950X that other work was
using. The `lean` commands ran with `-j2` and their order changed each round, after one round that
was discarded. `verify` sets no thread count for `lean`. The operating system's file cache was warm.

Trace a verification by setting `LEANCIL_TRACE_DIRECTORY`, whose `.jsonl` files record the time of
each process. Change a comment in the proof to measure an edit, and set
`LEANCIL_DISABLE_SUCCESS_CACHE=true` to measure a first verification:

```sh
dotnet build Examples/Assembly -c Release
leancil extract Examples/Assembly/bin/Examples.dll "Loops::FillWords(ulong&,ulong,int)" \
  artifacts/FillWords
LEANCIL_TRACE_DIRECTORY=artifacts/trace leancil verify artifacts/FillWords \
  --proof Examples/Proofs/FillWords.lean
```

Then save both snapshots and time a run with each. Edit `artifacts/FillWords/Proof.lean` after the
saves to measure an edit:

```sh
lake build CIL
dir=artifacts/FillWords
sep=:; [ "$OS" = Windows_NT ] && sep=';'
elaborate() { lake env sh -c "LEAN_PATH=\"\$LEAN_PATH$sep$dir\" lean -j2 --root=$dir $*"; }
cp Examples/Proofs/FillWords.lean $dir/Proof.lean
grep '^import' $dir/Proof.lean > $dir/Header.lean
elaborate -o $dir/Extracted.olean $dir/Extracted.lean
elaborate --incr-header-save=$dir/header.snap $dir/Header.lean
elaborate --incr-save=$dir/full.snap $dir/Proof.lean
time elaborate -o $dir/Proof.olean $dir/Proof.lean
time elaborate -o $dir/Proof.olean --incr-load=$dir/header.snap $dir/Proof.lean
time elaborate -o $dir/Proof.olean --incr-load=$dir/full.snap $dir/Proof.lean
```
