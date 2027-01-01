# Proof cost measurements

<!-- audience: maintainers -->

Use two measurements of the same tree to distinguish variation between runs from a change in
proof cost. The reports include the cost of each command and the total for its module.
[CI operation](../CI.md#proof-cost) defines the measures and thresholds;
[validation](../VALIDATION.md#proof-cost) gives the commands that compare a head with its base.

## Measuring the noise of a tree

Measure one tree twice and compare the two reports with a 0% threshold, so every difference is
listed:

```sh
dotnet run --file scripts/ProofCost.cs -- measure --tree . --libraries --output artifacts/cost/first.json
dotnet run --file scripts/ProofCost.cs -- measure --tree . --libraries --output artifacts/cost/second.json
dotnet run --file scripts/ProofCost.cs -- compare --base artifacts/cost/first.json \
  --head artifacts/cost/second.json --threshold-percent 0
```

`--jobs <count>` sets how many modules are measured at once; `--module <name>` measures one
module and the checkout modules it imports instead of every test library. A manual run of the
verification workflow on a commit main has published reports the same comparison for the hosted
runner.

## Reading a difference

- Frontend heartbeats can vary by a few dozen on the same tree. CI flags an increase only
  when it exceeds both 5% and 50,000 heartbeats.
- Kernel heartbeats, proof-object counts and olean bytes are reproducible for identical sources,
  compiled imports and toolchain. Check the imports when a proof's cost changes with no edit
  to its source.
- Find the named declaration in the report to see how much it contributes to the module total.
  CI compares module totals when the base and head contain the same rows.
- Use the measurement step in the verification job log for elapsed time and the number of
  modules and commands measured. Module measurements overlap when multiple workers run.
  Elapsed time depends on runner load and does not decide the comparison.

## Stepping budget

Four walks of known length in the shared stepping tests run under a `maxHeartbeats` limit of
their step count times a budget per step, and the build fails when their steps become slower than
the margin allows. The unit is that of `maxHeartbeats`, 1,000 of the heartbeats in a report. A
report also counts work outside the limit, such as the kernel check, so a walk that passes can
report more than its limit.

| Walk | Steps | Budget per step | Limit | Limit it needs |
| --- | ---: | ---: | ---: | ---: |
| `cil_checked_steps` over stores and loads through one reference, `Tests.StoreFacts.checked_walk_budget` | 51 | 110 | 5,610 | 4,900 to 5,000 |
| `cil_contract_steps` over the same body, `Tests.StoreFacts.contract_walk_budget` | 51 | 110 | 5,610 | 4,800 to 4,900 |
| `cil_contract_steps` through eight calls, `Tests.MethodContract.call_walk_budget` | 10 | 175 | 1,750 | 1,580 to 1,600 |
| `cil_contract_steps (snapshots := ..)` with twelve stores to four locals, `Tests.LocalSnapshotSteps.snapshot_walk_budget` | 42 | 270 | 11,340 | 10,200 to 10,300 |

Each walk fails at the lower number of the last column and passes at the higher, so its limit
leaves at least 9% above its need. The limit also covers the preparation of the walk's facts, which
happens once at entry and, in the snapshot walk, once after each store. The checked, contract and
call walks exceed their limits if they prepare their facts at every step. The snapshot walk passes
an empty fact list, so its limit does not detect repeated preparation.

`Tests.ContractCalls.wrong_callee` and `wrong_argument` give `cil_contract_step` evidence that does
not match the call, under limits of 300 and 550. They need up to 240 and 440, and one more attempt
to step the call exceeds either limit.

Build the walks, which fails if one exceeds its limit:

```sh
lake build Tests.StoreFacts Tests.MethodContract Tests.LocalSnapshotSteps Tests.ContractCalls
```

To find the need again, lower the `maxHeartbeats` line above the walk until its module fails to
build. Make a walk cheaper, or show what the extra work checks, before raising a budget. The
[stepping suite](../VALIDATION.md#stepping-scaling) checks separately that the cost per step does
not grow with the length of a walk.

## Measuring one module of another package

The frontend runs without the C# driver, from any Lake package that depends on LeanCIL. From the
package directory:

```sh
lake env lean --run .lake/packages/leancil/scripts/ProofCost.lean <module> <source.lean> <report.json> <output.olean>
```

`<module>` is the module name of `<source.lean>`, `<report.json>` receives one row per command
and one for the module, and the optional `<output.olean>` receives the compiled module. The
package's dependencies must be built first. To compare two versions of a source, measure both
against the same compiled dependencies. The frontend does not certify a proof; an error in any
command makes the module unmeasured.
