# Performance

<!-- audience: maintainers -->

Use these commands to measure LeanCIL's proofs, library modules, extractor and CI artifacts.

| You are changing | Measure | Page |
| --- | --- | --- |
| Tactics, lemmas or anything proofs elaborate against | Heartbeats and olean bytes per proof | [Proof cost](ProofCost.md) |
| `cil_instruction_equations`, or the code list of emitted methods | Heartbeats per instruction as methods grow | [Instruction lookups](InstructionLookups.md) |
| A slow proof inside a `CIL/` module | Elaboration time of that module | [Proof work](ProofWork.md) |
| The extractor | CPU time, allocated bytes and gen2 collections per workload | [Extraction](Extraction.md) |
| How `leancil verify` runs `lean` on an edited proof, or whether it loads Lean's snapshots | Elaboration time with and without a snapshot, and what a snapshot costs | [Incremental snapshots](IncrementalSnapshots.md) |
| `leancil watch`, or what it reuses between edits | Time from a save to its certificates, per edit | [Watch](Watch.md) |
| First use of a published tool | Add verification time excluding installation, with an empty cache, on reuse and with a rebuild | [Windows first use](LibraryDistribution.md#windows-first-use) |
| Packing or restoring the certified library | Archive bytes, pack and restore time | [Library distribution](LibraryDistribution.md) |
| Packing or restoring the Lean toolchain in CI | Archive bytes, compression and restore time | [Toolchain distribution](ToolchainDistribution.md) |
| The programs that `scripts/PrepareFixtures.cs` shares between suite jobs | Builds avoided, and the seconds to produce and authenticate them | [Shared fixture builds](FixtureBuilds.md) |
| Fold discovery in `CIL/Extraction/Folds.lean` | Kernel time of role discovery | [Fold discovery](#fold-discovery) |
| Constructor binding in `CIL/Runtime/Net11WinX64`, or how `cil_evaluated` writes a package | Kernel time of one bound extraction and its consumer proof | [Bound constructor packages](#bound-constructor-packages) |
| A test suite or its harness | Suite seconds | [Suite times](#suite-times) |

## Reading a measurement

- Compare heartbeats, olean bytes, kernel heartbeats and proof objects on the same toolchain.
  Frontend heartbeats can vary by a few dozen between runs of the same tree.
- Wall and CPU time depend on the machine and its load. Compare two times only when both were
  taken in one session on one machine with nothing else running, and repeat each at least once.
- Stage times inside a suite overlap (a fixture time includes its Lean calls), and modules
  compile concurrently. Do not add stage or module savings to predict a job's time.

## Scaling suites

These suites check how verification cost grows with the size of the input. Run one with
`dotnet run --file scripts/Test.cs -- --suite <name>`.

| Suite | Fails when |
| --- | --- |
| `core` | Frontend or kernel heartbeats per byte for a checked initialized aggregate store and load grow more than 1.25 times from 16 to 64 or from 64 to 256 bytes. Compiled reads of a 4,096-byte store exceed twice the time per cell of a 16-byte store in at least two of three paired samples. |
| `lookups` | Heartbeats per instruction grow more than 1.15 times from about 500 to about 2,000 instructions, kernel heartbeats per array element address grow more than 1.15 times from 128 to 512 addresses, kernel heartbeats per instruction of the scalar certificate or closed argument storage of bodies of 128 to 512 loaded, addressed or `calli` pointer locals grow more than 1.25 times, kernel heartbeats per instruction of the feature certificate of local loads, stores and addresses grow more than 1.25 times from 256 to 4,096 instructions or from 16 to 256 locals at a fixed length, the feature certificate's cost grows more than 4.5 times as much from 16 to 64 known local facts as from 4 to 16, the kernel heartbeats of one native method table step or one load of its first entry at 64 or 256 entries exceed 1.15 times those at 16 entries, the kernel heartbeats per index of a load of its last entry grow more than 1.15 times from 16 to 256 entries, the kernel heartbeats per byte of the call check's method name clause or of a metadata name's encoding grow more than 1.15 times from 20 to 80 or from 80 to 320 bytes, the kernel heartbeats per call of an embedding grow more than 1.15 times at four times the calls, or the heartbeats per call site of the managed-call check grow more than 1.35 times at four times the call sites; see [instruction lookups](InstructionLookups.md) |
| `stepping` | Checked stepping exceeds its per-instruction growth budgets, or a scalar or memory body costs more than 1.10 times its [reference per instruction](#stepping-cost-per-instruction); see [validation](../VALIDATION.md#stepping-scaling) |
| `scaling` | The certificate of a six-method call graph exceeds the default heartbeat limit, kernel heartbeats per layout of the header struct layout check over nested or over generic structs, or of a method's layout check over nested structs, grow more than 1.5 times from 64 to 512 structs, 512 structs of either kind do not check within 8 GiB, or a fourfold increase in virtual or indirect target entries (8, 32, 128) costs more than six times the kernel heartbeats |
| `excluded` | Certificates with hundreds of excluded and live sites exceed the default heartbeat limit |

### Stepping cost per instruction

The `stepping` suite limits what `cil_checked_steps` spends on one instruction of a body that adds
two words and of a body that stores and loads a word through a reference. The figures are for Lean
4.37.1, and each limit is 1.10 times its figure:

| Body | Instructions | Frontend heartbeats | Kernel heartbeats | Proof bytes |
| --- | ---: | ---: | ---: | ---: |
| scalar | 14 | 89,489 | 3,913 | 5,857 |
| scalar | 62 | 59,364 | 1,860 | 2,777 |
| scalar | 254 | 52,458 | 1,408 | 2,099 |
| memory | 15 | 106,889 | 4,498 | 7,064 |
| memory | 63 | 62,252 | 2,074 | 3,179 |
| memory | 255 | 51,616 | 1,503 | 2,268 |

The cost of stating the theorem and entering the method is shared by all instructions, so a short
body costs more per instruction. Heartbeats and bytes repeat between runs to well under 1%. Measure
against a compiled checkout:

```sh
dotnet run --file Tests/SteppingScaling.cs -- --package . --workloads scalar,memory
```

The figures are in `InstructionReference` of `Tests/SteppingScaling.cs`. The run also records
milliseconds per instruction, which depend on the machine and have no limit.

### Struct fields in classes

The `scaling` suite checks a constructor with 16, 64 and 256 distinct struct fields and as many
layout declarations. The kernel checks the scoped index, field selection and all supplied layout
indices. A fourfold increase in both counts may cost at most eight times the heartbeats.

```sh
lake build Tests.ClassLayoutScaling
```

### List operations

The list fixture in `Tests/Lists.cs` counts runtime allocation heartbeats for 64, 256 and 1,024
elements. It reads every element in reverse after appending. A separate run replaces every element
and reads both the original and updated lists. Quadrupling the element count may cost up to eight
times as many heartbeats. Reads can traverse a path without allocating, so the test also bounds
the longest lookup path by the bit length of the element count.

Overwriting one element while reading both live lists has a fivefold limit for four times
the updates. For identities 0 and 1, the table retains two nodes. For identities 0 and
65,536 it retains 17 nodes, including branches leading to the second list. The updated list
retains one element in both cases.

Lean 4.35.0 on the Ubuntu 26.04 CI runner used the following runtime heartbeats. The first
two workloads vary the number of elements. The last two vary the number of replacements.

| Workload | 64 | 256 | 1,024 |
| --- | ---: | ---: | ---: |
| Append and read | 3,629 | 11,298 | 51,240 |
| Append, replace and read both snapshots | 5,625 | 23,360 | 105,548 |
| Replace and read both lists, identities 0 and 1 | 3,198 | 10,046 | 39,998 |
| Replace and read both lists, identities 0 and 65,536 | 6,036 | 21,656 | 86,168 |

```sh
lake build Tests.CollectionScaling
```

### Package pin indexes

The `core` suite measures the kernel cost of constructing both indexes for an ordered package.
The 128-, 512- and 2,048-pin fixtures each allow 10,000 heartbeats per pin. Separate checks
measure how the cost of querying a shared index grows with the number of methods.

```sh
lake build Tests.PinnedIndexScaling
```

## Suite times

`scripts/CI/verification-durations.json` includes each suite's verification and verified-output
measurement on the hosted runner. The file records the source runs and how their times are combined.
Print the resulting jobs and their estimated minutes with:

```sh
dotnet run --file scripts/EstimateVerificationSchedule.cs -- --jobs
```

A job's summary and each suite's transcript report the suite's verification time; see
[CI operation](../CI.md).

## Integer math fixtures

The `math` suite proves 40 wrappers of `Math` against a table of 21,804 runtime results. It splits
them into one shard per processor, up to eight, and then replays all shards together.
Each shard starts a Lean process. Within a process, asynchronous elaboration can check several
declarations concurrently. The Lean 4.37.1 frontend uses hardware concurrency for each shard.
`LEAN_NUM_THREADS` controls the native replay worker pool. To limit frontend workers when
profiling a generated `Batch.lean` file directly, pass `-j` to `lean`.

For the four-shard figures below, set `DOTNET_PROCESSOR_COUNT=4`, `LEAN_NUM_THREADS=1` and
`LEANCIL_TRACE_DIRECTORY` to a directory for the per-shard `.jsonl` traces. Changing
`DOTNET_PROCESSOR_COUNT` also affects other .NET work in the suite. Compare elapsed time
for the complete run and record CPU time and peak memory across all processes. Shard times
overlap.

```sh
dotnet run --file scripts/Test.cs -- --suite math
dotnet run --file scripts/ProofCost.cs -- measure --tree . --artifacts artifacts/IntegerMath \
  --output artifacts/math-cost.json
```

With Lean 4.37.1 on a shared Windows machine with an AMD Ryzen 9 9950X, the four shards took 19 to
24 seconds each in three runs and differed by at most 1.4 seconds within a run. The joint replay
took 46 to 56 seconds on one thread.

The fixtures cost 779 million heartbeats, of which the kernel uses 319 million. The largest shares are:

| Part | Share of all heartbeats | Share of kernel heartbeats |
| --- | ---: | ---: |
| Elaborating the boundary tables | 25% | under 1% |
| Evaluating every boundary row in the kernel | 21% | 51% |
| The shared prefix of each wrapper proof | 12% | 4% |
| Checking method bodies against their metadata | 6% | 15% |

Each other part is at most 4% of all heartbeats.

## Gate and dispatch costs

Gate validation indexes comparison targets by profile and variant and follows each comparison
edge once. For *V* variants and *R* rows, this takes expected O(V + R) work.

The extractor validates a class's base chain once and returns its ancestors nearest first.
During a read-only layout pass, it indexes inherited and declared fields once per class
reference. For *F* fields and *A* slot requests, field enumeration and lookup take expected
O(F + A) work.

The strict-binding auditor checks the parent graph in one pass when parent rows precede their
children. In other row orders it records completed chain depths. If a chain fails validation,
the auditor follows the parent links to identify the cycle or invalid row.

The first virtual dispatch query for an owner builds a membership bitmap over the validated
graph. A balanced map bounds classification at O(n log n) for *n* physical rows. Subsequent
queries reuse the owner's bitmap. The auditor reads members in physical row order and checks
the target table at each reachable call site. Exact-class queries select the owner directly.

The translation checker shares virtual slot resolution across a class hierarchy. Each reachable
class summary records its nearest matching declaration, its class identities and the owners named
by explicit overrides. Extending a summary checks overrides in both directions. Cycle detection
marks each cyclic path as unable to reach the slot. For a finite catalog with distinct identity
keys and bounded signature and name sizes, the ordered-map work is
O(N log N), where N counts classes, method declarations, override entries and virtual targets.
Strictly ascending or descending indirect-call tokens take one pass to certify distinctness.
Other token orders track 64 metadata rows per occupied bitmap word. When tokens recur, the
checker compares full identities, including declaring owners and generic arguments.
The default certificate checks the supplied catalog. The physical metadata covered by the deep
binding audit is described in [soundness evidence](../SOUNDNESS-EVIDENCE.md).

Run the gate, dispatch and scaling fixtures with these commands.

```sh
dotnet run --file scripts/Test.cs -- --suite gates
dotnet run --file scripts/Test.cs -- --suite dispatch
dotnet run --file scripts/Test.cs -- --suite scaling
```

## Fold discovery

`docs/performance/fold-roles/ThrowScaling.lean` measures the kernel evaluating `foldRoles` on
4,096 message loads with no admitted throw fold. The statement uses `decide +kernel`;
[fold discovery](../VALIDATION-EXPORTS.md#fold-discovery) bounds the scan at each message load.

Build the imported module, then time the file:

```sh
lake build CIL.Extraction.Folds
lake env lean -Dprofiler=true docs/performance/fold-roles/ThrowScaling.lean
```

To check scaling, double the size (`4096`, at each occurrence in the file) in a scratch copy
and compare. The time should about double; a fourfold increase indicates an unbounded scan per
load. There are no reference figures for this file. The `lookups` suite checks addressed locals
with a failing limit.

## Bound constructor packages

A single caller whose throw is bound to a CoreLib constructor defines `boundPackage` with `cil_evaluated`.
The kernel evaluates the binding in `Extracted.boundPackage_eq` and checks the package rows in `Extracted.translation_valid`.
Consumer proofs can read the checked literal through `boundPackage`. Reducing `managedPackage` evaluates the binding again.
Evaluating a binding costs more heartbeats the longer its caller is, and a single caller of 509 instructions needs more
than the default 200,000. The extraction therefore raises `maxHeartbeats` for `boundPackage` and `method<n>Binding`
alone, so the declarations after a failed binding still end at the default limit.
See [proof binding](../PROOFS-BINDING.md).

Binding several constructor sites in one caller checks its header, instruction stream and operand
table once. Each site selects a decoded `newobj` and reads the four token bytes at its physical
offset. A single site reads the instruction and byte lists directly. Multiple sites share indexed
instructions and bytes. The binder checks each distinct MemberRef in first-use order and requires
repeated occurrences to name the same complete method specialization.

For the seven CoreLib methods in the range-exception constructor chain, the library stores the
decoded methods and their metadata indexes as literals. Lean checks each literal against the
decoder when it builds the library. Caller proofs can then read the method or look up an index
without decoding CoreLib again.

After the `evidence` suite has written `artifacts/Throws/Percent`, time the extraction and its
boundary proof:

```sh
dir=artifacts/Throws/Percent
sep=:; [ "$OS" = Windows_NT ] && sep=';'
lake env lean -Dprofiler=true -Dprofiler.threshold=100 -o $dir/Extracted.olean $dir/Extracted.lean
lake env sh -c "LEAN_PATH=\"\$LEAN_PATH$sep$dir\" lean -Dprofiler=true $dir/BoundaryProof.lean"
```

### Caller size and memory

For a caller bound to one exception constructor, the kernel reduces
`constructorImage?` while checking `Extracted.boundPackage_eq`. Its `inferFlow?` walk reads
the instruction, fold role and supplied feature state at each visited position with
`indexedRead?`. These reads share list suffixes. The worklist stores inferred stacks in a
tree keyed by instruction index and shares unchanged subtrees across updates. The result has
one entry per instruction, with `none` for each unreachable site.

On Windows x64 with Lean 4.37.1, elaborating the whole extraction with one thread uses the
following peak working sets. The measured range ends at 307 instructions. Methods with
different branches, handlers or stack depths can have different costs.

| Rounds | IL instructions | Peak working set |
| ---: | ---: | ---: |
| 10 | 107 | 1,351 MiB |
| 20 | 207 | 1,759 MiB |
| 30 | 307 | 2,153 MiB |

Run these commands from the repository root after `lake build`. The generated methods use
unrolled arithmetic so the caller grows while the constructor and its dependencies stay fixed.
GNU time reports maximum resident memory in KiB on Linux. On Windows measure the peak working
set of the Lean process itself.

```sh
dir=.work/long-callers
mkdir -p "$dir"
dotnet new classlib -o "$dir" -n Callers -f net11.0
{
  echo 'public static class LongCallers {'
  for n in 5 10 20 30; do
    echo "public static ulong R$n(ulong x) {"
    for i in $(seq 1 "$n"); do
      echo "x = (x * $((2*i+1))UL) ^ (x + ${i}UL);"
    done
    echo 'if (x == 0UL) throw new System.InvalidOperationException("value 0"); return x; }'
  done
  echo '}'
} > "$dir/Class1.cs"
dotnet build "$dir" -c Release -o "$dir/out"
dotnet build Extractor -c Release
for n in 10 20 30; do
  dotnet Extractor/bin/Nethermind.LeanCIL.dll extract "$dir/out/Callers.dll" \
    "LongCallers::R$n(ulong)" "$dir/R$n"
  lake env /usr/bin/time -v lean -j1 "$dir/R$n/Extracted.lean"
done
```

### ItemPool.Rent

`ItemPool::Rent()` binds its caller to six CoreLib rows. The kernel checks the bound caller and
the runtime rows, then derives each constructor's decoder equation from its validated row at
the corresponding program index. The evidence, attribution and translation proofs read the
caller's original method, body and links from that checked value.

Run the pool suite to generate the extraction, then collect the per-command profile:

```sh
dotnet run --file scripts/Test.cs -- --suite pool
lake env lean -j1 --run scripts/ProofCost.lean Extracted \
  artifacts/ItemPool/Rent/Extracted.lean artifacts/ItemPool/rent-cost.json
```
