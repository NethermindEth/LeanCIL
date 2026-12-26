# Explicit external effects

An external-effects manifest admits selected static calls without claiming that LeanCIL
implements their runtime behavior. The extracted instructions, method bodies and exception
clauses remain unchanged. Ordinary `CIL.Safety.invoke` refuses an unlinked external effect.

Use the opt-in `CIL.Safety.ExternalExecution` runner to supply an interpretation in Lean and
compose conditional proofs over that interpretation. This is not a concurrent CLR model.

## Extraction

```text
leancil extract application.dll 'Type::Method()' extracted \
  --external-effects external-effects.json
leancil check extracted
```

The explicit manifest has schema 1:

```json
{
  "schema": 1,
  "opaqueTypes": ["System.Object"],
  "calls": [
    {
      "assembly": "System.Threading, Version=11.0.0.0, Culture=neutral, PublicKeyToken=b03f5f7f11d50a3a",
      "signature": "System.Void System.Threading.Monitor::Enter(System.Object,System.Boolean&)"
    },
    {
      "assembly": "System.Threading, Version=11.0.0.0, Culture=neutral, PublicKeyToken=b03f5f7f11d50a3a",
      "signature": "System.Void System.Threading.Monitor::Exit(System.Object)"
    }
  ]
}
```

Calls must match the full assembly identity and exact closed signature. The first slice
supports static, non-generic `call` sites and the exact runtime `System.Object` opaque
identity. Other overloads, instance calls and unsupported types remain rejected.
Registered runtime models retain precedence; an external declaration does not replace one.

The native descriptor's path and SHA-256 are recorded in `identity.json`. `check` reopens it
and rejects drift. The generated environment records each admitted typed method reference.
The Lean decoder checks the original static call shape and metadata; it does not erase a
call, substitute an arbitrary implementation, or grant a runtime guarantee from a digest.
Root `System.Object` field loads now retain the object-reference scalar kind needed by
object locals. Unnamed generic class fields remain opaque.

## Proof interface

`CIL.Safety.External.Handler World` interprets the exact `MethodRef`, checked arguments,
caller memory and consumer-owned abstract world. It returns one `Effect World`:

- `returned memory world values`: resume the original caller after validating return arity
  and values;
- `raised memory world fault object`: use the original exception clauses and unwind
  continuations; a runtime exception in a protected region needs its exception object;
- `blocked`: preserve the entire original continuation and state.

`External.enter` uses the selected compiled method's argument and frame checks.
`External.step` delegates ordinary instructions to the checked CIL step and reuses handler
recovery. Managed caller continuations retain the call-site pc until the child returns, so
child exceptions meet the caller's handlers at the original call.

`External.run` executes a finite instruction prefix. `advanced` is an unfinished prefix,
not a completed result; `blocked` is pending, not a successful return or a runtime fault.
`settled` retains whether the thread returned or raised. Tail calls and construction are
explicitly unsupported in this first runner.

`Handler.Preserves`, `step_preserves_world` and `run_preserves` compose an invariant of the
external world across checked execution. The invariant must be proved for normal and
exceptional external outcomes. These theorems do not infer protected-memory invariants,
runtime correspondence or progress.

## Monitor example

The optional [Monitor model](../Examples/Monitor/MonitorModel.lean) uses a stable object
allocation identity, one owner and recursive depth. It models the exact two-argument Enter
and one-argument Exit overloads compiled by an object lock:

- free or reentrant acquisition grants one level;
- another owner's acquisition remains pending;
- successful acquisition writes the caller's initially clear `lockTaken` flag;
- release requires ownership and removes exactly one level.

The model's normal-call premises include live non-null objects, valid caller flag storage
and no asynchronous interruption during acquisition. Invalid calls remain unsupported,
not fabricated CLR exception theorems. Monitor implementation, object headers, atomic
updates, memory visibility, `Wait`/`Pulse` and fairness are outside this model.

The [rundown example](../Examples/Monitor/RundownGate.cs) keeps its original object lock,
inline state updates and `finally` lowering. Its proof uses the actual extracted program.
The universal claim is consistent ownership/depth across every finite prefix under the
declared model. Concrete controls additionally exercise admission, completion, failed
settlement, close, observation and normal release. Admission controls retain an outer
reentrant level and stop contention at the original Enter instruction before the count
changes. A compiled mutation omitting Exit still extracts and returns normally, but a
kernel-checked counterexample refutes the original release expectation.

This is not yet a universal functional refinement of the rundown state machine. A client
proof must separately establish count bounds, settlement preconditions, stable lock
identity, coverage of competing accesses and any reentrant callback exposure.

## Validation

Run the `monitor` suite through the standard runner:

```text
dotnet run --file scripts/Test.cs -- --suite monitor
```

The suite extracts and rechecks all five unchanged methods, rejects undeclared effects and
wrong signatures, and verifies the composed proofs through the normal kernel replay and
axiom audit. Descriptor drift is rejected on replay. Retain `identity.json`, the original
extracted program, the complete proof and
`verified.json`; extraction alone is not proof evidence.
