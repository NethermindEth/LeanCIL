# Array pools

LeanCIL models `ArrayPool<T>.Shared`, `Rent(int)` and `Return(T[], bool)` for integer, native integer, Boolean and char elements.
Rent and Return retain their `callvirt` opcode and receiver null check.
Custom pool implementations, `ArrayPool<T>.Create`, floating-point elements and reference-bearing elements are unsupported.

## Runtime inputs

`Memory.pools.shared` binds each closed element type to its actual shared pool object.
`Memory.pools.choices` supplies successive runtime outcomes: pool identity, actual capacity, initial bytes and whether the pool retains the returned storage.
A supplied capacity must be at least the requested length; contents may contain arbitrary old data.
Proofs intended to cover arbitrary executions must quantify over the admitted outcomes rather than assume exact capacity or zeroed rentals.
Missing outcomes stop with an unsupported-model fault.

A reuse outcome names a previous rental number whose storage was returned and retained by the same pool.
Supplied storage must have no existing borrower-visible allocation identity; represented storage must use a reuse outcome.
The new rental receives a fresh logical identity and the retained bytes.
Its former aliases never regain byte authority, and comparing returned rental references is unsupported.
Logical rental identities do not assert that the runtime allocates a new physical array for every Rent.

## Ownership and cleanup

Each successful Rent adds an obligation to `memory.pools.obligations`.
Return consumes that obligation and removes every read/write view of that rental, including views held through spans or byrefs.
The managed allocation remains live: returning an array is not garbage collection.
Returning twice, returning an unrented array or returning to a different pool stops with a protocol violation, not a promised CLR exception.

Use `CIL.Safety.PoolBalanced before after` as a method postcondition when the method must leave rental ownership unchanged.
It requires the same outstanding rental identities before and after the call.
A method that deliberately transfers a rental to its caller needs a postcondition describing that transfer instead.
Omitting Return can still produce a correct value; the outstanding obligation prevents proving balanced cleanup.
This checks cleanup on terminating paths, not eventual Return by a nonterminating program.

`Return(array, clearArray: true)` clears the entire capacity when the pool retains the array.
The call narrows `clearArray` to a Boolean byte before testing whether it is nonzero.
A pool that discards it need not clear it, so this API does not guarantee secure erasure.
This follows the [ArrayPool.Return contract](https://learn.microsoft.com/dotnet/api/system.buffers.arraypool-1.return?view=net-11.0).

The `arraypool` suite checks compiled `try/finally` cleanup on ordinary returns, early returns, division exceptions and failed nested rentals.
Exceptional postconditions can inspect `invokeWithFaultState` and its `unwoundMemory`.
Borrower contracts are in `CIL.Safety.ArrayPoolContracts`, with clearing and preservation lemmas in `CIL.Safety.ArrayPoolLemmas`.
Allocation correspondence is proved in `CIL.Safety.PoolRenaming`.

## Assumptions

Shared-pool bindings and runtime choices must describe the real execution, including prior contents and retention decisions.
`Memory.WellFormed` requires all recorded pool identities to lie below `nextIdentity`.
Memory equivalence includes pool state, and allocation renaming transports it along with the array storage.
Runtime-call correspondence may extend the allocation map when Rent creates a logical rental.
As with ordinary array allocation, proofs assume runtime allocation availability beyond the modeled length checks.
No other thread may access a rental while the verified borrower owns it.
The model checks the borrowing protocol; it does not verify the framework's pool implementation or its scheduling and retention policy.
