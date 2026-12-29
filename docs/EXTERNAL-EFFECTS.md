# Explicit external effects

Explicit effect selections admit static or assumed-interface calls without claiming that LeanCIL
implements their runtime behavior. The extracted instructions, method bodies and exception
clauses remain unchanged. Ordinary execution supplies no implementation for effect-only calls.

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

Calls must match the full assembly identity and exact closed signature. The optional `kind`
is `"static"` by default; `"interface"` selects an assumed-interface `callvirt`.
Both forms require nongeneric members of nongeneric types and unprefixed calls.
The only additional opaque runtime identity is the exact `System.Object` root.
Other overloads, ordinary class-instance calls and unsupported types remain rejected.
Registered runtime models retain precedence; an external declaration does not replace one.
Pinned managed callees retain their bodies and links even when the descriptor names them.
An explicitly imported or locally assumed summary may additionally have an effect provider
on its existing slot; that provider does not certify the summary.

An assumed interface member can instead be selected directly:

```text
leancil extract application.dll 'Type::Method(Spec.ILimits)' extracted \
  --assume-interface-effect 'Spec.ILimits::get_MaxSize()'
```

These selectors share assembly qualification, receiver restrictions and binding identity with
[assumed interface contracts](CONTRACT-INTERFACES.md#assumed-interface-contracts).
Selecting a summary and effect for the same member creates one binding with both roles.
An interface effect reuses the existing typed import slot and metadata checks, including the
null-receiver check before any handler runs. A slot declares call shape, not a callee body or
a logical guarantee. Effect-only bindings therefore generate no `Extracted.ImportsHold`
premise. When a summary is also selected, its existing empty-footprint restriction and
`HoldsGiven` premise remain; an effect interpretation does not discharge either.

The native descriptor's path and SHA-256 are recorded in `identity.json`. `check` reopens it
and rejects drift. The decoded method records its explicit external-call declarations.
Identity schema 5 records resolved `assumedCalls` and replayable `callAssumptions`, alongside
the selection-file pin. The Lean decoder checks the original call shape and metadata; it does
not erase a call, substitute an arbitrary implementation, or grant a runtime guarantee from a digest.
Only reached, checked effect bindings enable external operand admission. Within that extraction,
exact root `System.Object` field loads can retain the object-reference kind needed by object locals.
Without that capability, field classification and local metadata admission retain ordinary behavior.
An unused manifest selection does not enable these extensions. Unnamed generic class fields remain opaque.

Call admission is separate from runtime semantics. Managed links, builtin models and external
declarations have distinct claims in `CIL.Extraction.CallAdmission`. A declaration never makes
`callModelled` true. Layout environments contain only layout metadata and retain their original
whole-environment validation.

## Proof interface

Import `CIL.Safety.ExternalEffects` for the contract vocabulary independently of the execution
driver. Monitor ownership, wait queues, clocks, scheduling and runtime correspondence belong
to the consumer, not this module.

`CIL.Safety.External.Handler World` interprets the exact `MethodRef`, checked arguments,
caller memory and consumer-owned abstract world. It returns one `Effect World`:

- `returned memory world values`: resume the original caller after validating return arity
  and values;
- `raised memory world fault object`: use the original exception clauses and unwind
  continuations; a runtime exception in a protected region needs its exception object;
- `blocked memory world`: retain the original caller continuation while recording the effect's
  new memory and world. A consumer can release ownership and register a waiter without
  completing the call; retrying the same continuation can later reacquire and return.

`External.invoke program handler fuel method arguments memory world` uses the selected
compiled method's argument and frame checks.
Arguments are ordinary checked values or typed symbolic class-field references.
The optional driver keeps field identity and receiver identity, never exposing the
model's class offset as a CLR pointer. A consumer interprets atomic field access through
checked field loads and stores. Ordinary CIL execution still refuses scalar class-field addresses;
struct-typed class fields retain their ordinary separately allocated storage and address semantics.
Symbolic operands cannot be returned as ordinary values, used in pointer arithmetic or
carried across `leave`. `Handler.ofValues` adapts consumers that need only ordinary values
and explicitly refuses symbolic field arguments.
The operand adapter delegates ordinary instructions to the checked CIL step. Both ordinary
and external execution use `runExecution`, one shared loop over Lean's standard `ExceptT`.
Managed calls, tail calls, constructors, frame retirement and exception recovery have no
separate implementation in the external backend. A suspended request retains the return and
recovery continuations composed by that same loop.

The result is an `Outcome`: `returned memory world values`, `raised world fault`, or
`blocked pending`. A pending call exposes its original caller index and pc, current memory
and world. `External.resume handler pending` retries it without advancing its continuation.
Arguments are rechecked against the current memory before each retry. A consumer can change
memory or world while blocking, but cannot turn blocking into a successful return.

Fuel has the ordinary interpreter's recursive accounting: a managed child and its caller
each retain the remaining recursive budget. There is no global-step budget or extra step
to observe settlement. Fuel exhaustion and unsupported faults remain incomplete model
executions, not CLR exception theorems. External tail calls remain unsupported.
`External.Ensures` requires a finite normal return satisfying the selected postcondition;
blocking and every raised outcome fail that requirement.

`Handler.Preserves`, `interpret_preserves`, `invoke_preserves` and `resume_preserves` compose
an invariant of the consumer world. Handler preservation must cover normal, raised and
state-changing blocked effects. These theorems do not infer protected-memory invariants,
runtime correspondence, fairness or progress.

`ExternalExecutionAgreement` proves exact ordinary agreement for programs whose methods have
no external declarations, at identical fuel. This includes managed calls, tail calls,
constructors, handlers, final memory and complete fault states. Such execution never calls
the supplied handler and leaves its world unchanged.

## Monitor API coverage

The mechanism admits every public Monitor operation family with primitive parameters:
Enter, Exit, TryEnter with millisecond timeouts and optional acquisition flags, Wait with
millisecond timeouts and exit-context flags, Pulse, PulseAll, IsEntered and the contention
counter getter. The native suite checks the fixture against the runtime's public signatures.
Its synthetic consumer probes verify argument order, result marshalling and actual handler
invocation, not the meaning of Monitor operations.

TimeSpan overloads remain unsupported in this scope. Adding interpretations of the covered
operations requires consumer code and explicit declarations, not new builtin Monitor models.
In particular, the core defines no waiting or notification policy: stateful pending effects
provide the boundary needed for a consumer-owned Wait/Pulse model.

## Library boundary

`Method.externalCalls` carries `EffectBinding` records: an exact method reference and an
optional imported target. The target must lie in the declared import range, never among
extracted managed bodies. Closed/raw/body decoding carries the same bindings explicitly.
Layout environments and builtin model resolution are unchanged.
`ScalarFlowValid`, `scalarEmissionMatches` and local metadata checks default to ordinary operand
admission. Validated methods derive their external-operand capability from the same explicit
effect declarations for scalar transfer, field-address checks and local decoding. The native
extractor derives its matching capability from reached bindings, not a process-wide effect switch.
`DecodedAt` ties both its `BodyBound` witness and its body decoder to that method's
declaration-derived capability; ordinary `BodyBound` evidence defaults to disabled admission.
The optional driver never turns a symbolic field into a byte pointer.

`FrameAction` parameterizes its operand stack, defaulting to the original `List Value`.
The shared loop accepts an instruction/operand backend; ordinary `runFaulting` and
`invokeFaulting` are its `Id` specializations. Ordinary proof code uses
`runFaulting_zero`, `runFaulting_succ` and `invokeFaulting_eq` rather than unfolding the
specialization into computation-monad details.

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
The universal claim is consistent ownership/depth for every bounded invocation and pending
resumption under the declared model. Concrete controls additionally exercise admission, completion, failed
settlement, close, observation and normal release. Admission controls retain an outer
reentrant level and stop contention at the original Enter instruction before the count
changes. A compiled mutation omitting Exit still extracts and returns normally, but a
kernel-checked counterexample refutes the original release expectation.

This is not yet a universal functional refinement of the rundown state machine. A client
proof must separately establish count bounds, settlement preconditions, stable lock
identity, coverage of competing accesses and any reentrant callback exposure.

## Validation

Run the `monitor` and `interfaces` suites through the standard runner:

```text
dotnet run --file scripts/Test.cs -- --suite monitor
dotnet run --file scripts/Test.cs -- --suite interfaces
```

The suite extracts and rechecks all five unchanged methods, rejects undeclared effects and
wrong signatures, and verifies the composed proofs through the normal kernel replay and
axiom audit. Descriptor drift is rejected on replay. Retain `identity.json`, the original
extracted program, the complete proof and
`verified.json`; extraction alone is not proof evidence.
Interface controls cover effect-only and mixed summary/effect bindings, normal execution,
null rejection and blocking/resumption without manufacturing contract premises.
