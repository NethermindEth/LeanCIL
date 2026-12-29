# AGENTS instructions

LeanCIL extracts .NET CIL into Lean and proves properties of the compiled code. Start with
[README](./README.md); [PROOFS](./docs/PROOFS.md), [SOUNDNESS](./docs/SOUNDNESS.md) and
[VALIDATION](./docs/VALIDATION.md) describe the automation, the trust boundary and the suites.

## Building and testing

- `lake build` builds only `CIL`. Before pushing a change under `CIL/`, build every library:
  `lake build $(sed -n 's/^name = "\(.*\)"/\1/p' lakefile.toml | tail -n +2)`.
- Run one suite with `dotnet run --file scripts/Test.cs -- --suite <name>`; names are in VALIDATION.
  Run concurrent suites in separate checkouts, since they build and mutate `artifacts/`.
- Stepping, return and contract tactics are shared by `Tests/Automation`, `Tests/StoreFacts`,
  `Tests/MethodContract`, `Tests/CodeAt`, the examples and the `loops`, `outlines-control`,
  `outlines-objects`, `outlines-buffers`, `structoutlines`, `receiveroutlines`, `wordreader` and
  `savedwordreader` suites. A tactic change must pass all of them.

## Writing code

Write for the next reader. [Semantics.lean](./CIL/Semantics.lean) evaluates instructions.
[Execution.lean](./CIL/Safety/Execution.lean) defines checked whole-method execution.

- Open each Lean file with a `/-! -/` docstring saying what it defines and where it fits. Give each
  definition, structure, tactic and non-obvious theorem a `/-- -/` docstring stating what it means
  or guarantees, not how it is computed.
- Keep lines under 100 characters in Lean and 120 in C#. Group a long `match` by instruction
  family under one-line comments; reorder only arms whose patterns are disjoint.
- Name values for what they hold (`memory`, `frame`, `width`), not `m`, `h1` or `x'`, and give
  magic numbers and repeated literals a name. In C#, split a method that does several things and
  name long conditions as locals or helpers.
- Comments are one or two lines stating an invariant or failure mode, not the mechanism. No plan
  vocabulary (phases, gates, option labels) in code, comments or PR text.
- Fix a wrong name, statement or definition where it stands; do not keep the old form as an alias,
  shim or compatibility path. Generated step equations and the goals consumers see after stepping
  are built from exact terms, so compare heartbeats on the shared tactic tests and list each
  consumer-visible change in the PR.

## Documentation

- Keep the README focused on project capabilities, limitations and getting started. Put proof API
  details, CI operation and performance measurements in `docs/`, with links from the README.
- Update documentation in the PR that changes the behavior. Describe current behavior, limitations
  and usage. Put current reference figures and the commands to reproduce them in `docs/performance/`.
  Keep implementation history, alternatives tried and before-and-after measurements in PR
  descriptions or git history. Track future plans in issues.
- When a guarantee or assumption changes, update its [owner and evidence](docs/SOUNDNESS-BOUNDARIES.md)
  and the linked soundness section. Classify each new executable operation there.
- Lean blocks in the README, `docs/` and `skills/` are elaborated by the `docs` suite unless marked,
  and documents for users cite nothing under `Tests/`; see
  [documentation checks](./docs/CI.md#documentation-checks).

## Proofs and tests

- Never weaken a contract, precondition or soundness check to make a proof go through. Report an
  unsupported extraction or composition as an issue instead.
- End each new theorem with `#print axioms`; `sorryAx` in any build output is a failure, even
  when the build succeeds. Wrap it in `#guard_msgs` where the axiom set is part of the contract.
- Pin an intermediate simp form in a test only when that form is what the test checks.

## Pull requests

- Use conventional commits with an area scope, such as `feat(safety):` or `fix(examples):`.
- PRs that touch the same files go in one stack: the bottom PR on the head of `main`, each child
  based on its parent's branch, linked with `gh stack link <bottom> ... <top>`.
- Land a stack by merging its top PR once every PR in it is green. Never merge a PR into a parent
  branch that has already landed; its changes would never reach `main`.
- `main` is squash-merged. Once a branch is pushed, bring in `main` or its parent by merging, not
  rebasing, so CI and reviewers keep their history.
- Label issues with an issue type and an `area:` label; label PRs with a kind (`feature`,
  `bugfix & reliability`, `performance`, `refactor & cleanup`, `documentation`, `ci & build`,
  `tests`) and an `area:` label. Add `consumer: <name>` when a downstream project drives the work.
