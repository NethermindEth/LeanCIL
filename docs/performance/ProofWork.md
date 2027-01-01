# Proof work measurements

<!-- audience: maintainers -->

This page describes how to time the elaboration of one `CIL/` module, and which proof forms keep
the slowest safety modules fast. Read it before changing a proof in `CIL/Safety/`, where one
module can take half a minute to compile. For the cost of proofs in tests and extracted output, use
[proof cost](ProofCost.md) instead.

## Timing a module

Build the module and its imports once, then compile the source file alone:

```sh
lake build CIL.Safety.Embedding.Step
lake env lean -Dprofiler=true CIL/Safety/Embedding/Step.lean
```

The command recompiles the file and writes nothing. Its time covers process startup, imports,
elaboration and kernel checking of that file; it excludes Lake's dependency rebuilding, olean
serialization and independent replay. Add `-o <file>.olean` to include serialization.

To compare a change, time the base and the changed source against the same compiled imports, in
one session, with nothing else running:

- Discard the first run after a build; its imports are cold.
- Alternate the two versions and run each at least twice. Report the spread across runs.
- The profiler's cumulative counters (`simp`, `dsimp`, type checking) overlap. Use them to find
  where time goes, not as additive savings.
- Modules compile concurrently in a build. Do not add module savings to predict the time of a
  cold library build or of a CI job.

After a change, check that the theorem statements and the `#print axioms` reports of the module
are unchanged, and that the compiled module passes `leanchecker` replay.

## Reference figures

The figures were taken with Lean 4.37.1 on Windows with an AMD Ryzen 9 9950X, warm imports and
`-Dprofiler=true`. Each is the median of at least three runs on a shared machine. Compare only with a
time taken on the same machine class and with the same options.

| Module | Seconds |
| --- | ---: |
| `CIL/Safety/MethodContract.lean` | 23.9 |
| `CIL/Safety/Embedding/Step.lean` | 12.2 |
| `CIL/Safety/InstructionRenaming.lean` | 11.5 |
| `CIL/Safety/Embedding/AppendLocals.lean` | 11.3 |
| `CIL/Safety/StepFlow.lean` | 7.2 |
| `CIL/Safety/AllocatingStepRenaming.lean` | 2.6 |

## Instruction-family proofs

Close impossible operand cases before inspecting the next operand. A padding proof can apply
the dispatcher-tail theorem as soon as the first operand is invalid. When a bind succeeds,
extract its result so the remaining proof only covers the successful branch.

In `step_observers`, `observer_ok` and `observer_thrown` already say that the observer check of
the given step is false. Close the check in the goal with `observer_if_false` instead of unfolding
`observerCount`.

Use a memory instruction's dispatch equation to rewrite its step directly. In
`instructionResult`, rewrite the outer guard and try the write correspondence first. Trying the
read lemma on a write forces the kernel to reduce the write while matching the lemma.

`CIL.Safety.OperandSteps` states each instruction whose case depends on its operands as a chain of
small tests that ends in `Dispatch.sharedTail`. The kernel checks these equations directly. A
theorem about both sides of a simulation relates the tests one at a time, with
`ResultRenamed.specified` for the operand check they share. Splitting the matches of `step` instead
visits every instruction in each such theorem.
