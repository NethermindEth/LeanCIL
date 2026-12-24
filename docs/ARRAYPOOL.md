# Array pools

LeanCIL models .NET 11's `ArrayPool<T>.Shared`, `Rent(int)` and `Return(T[], bool)` for integer, native integer, Boolean and char elements.
Rent and Return retain their `callvirt` opcode and check that the receiver is the bound shared pool for the closed element type.
The receiver can come from `Shared`, an argument or an instance field of a class.
A null receiver throws `NullReferenceException`, including when the array passed to Return is also null.
Returning a null array to the bound pool throws `ArgumentNullException`.
Custom pool implementations and `ArrayPool<T>.Create` are unsupported. The model also excludes floating-point elements, reference elements and user-defined structs, including `readonly struct` types.

## Runtime inputs

`Memory.pools.shared` binds each closed element type to its actual shared pool object.
`Memory.pools.choices` supplies the pool identity, actual capacity, initial bytes and retention decision for each successful rent.
The capacity can exceed the requested length and the contents can include old data.
A negative minimum throws `ArgumentOutOfRangeException`. A minimum above the modeled .NET array-length ceiling (`0x7fffffc7` elements) throws `OutOfMemoryException`.
Both checks precede selection of an outcome.
For a valid minimum, a missing outcome or a supplied capacity outside the range from the minimum through the ceiling stops execution with an unsupported-model fault.
A zero minimum admits only capacity zero, since the runtime then returns its shared empty array, and `CIL.Safety.rentArray_zero_empty` proves that such a Rent returns an empty array.
`CIL.Safety.rentArray_capacity` proves that a successful Rent returns at least the requested length with the exact closed element type.
Proofs covering arbitrary executions must quantify over the admitted outcomes.
Each zero-length rental receives a fresh logical identity, although the runtime returns the same empty array every time.
An empty array yields only end pointers, and comparing end pointers across allocations is unsupported, so the method cannot observe that these identities differ.

The source of the backing array determines its initial contents.

- `PoolContents.allocated` describes a newly allocated backing array. The shared pool zeroes a fresh `bool[]`, so every element starts false, including excess capacity. Other admitted primitive types, including `byte`, may use the supplied allocator bytes. [SharedArrayPool.Rent](https://github.com/dotnet/runtime/blob/v11.0.0/src/libraries/System.Private.CoreLib/src/System/Buffers/SharedArrayPool.cs) and [its allocation rule](https://github.com/dotnet/runtime/pull/121851).
- `PoolContents.supplied` describes an existing buffer whose earlier use is outside the modeled execution. The caller supplies its actual bytes, including any old contents.
- `PoolContents.reused` names a rental that this execution returned and the same pool retained. The new rental sees the stored bytes and receives a fresh logical identity. Former aliases never regain byte authority.

`CIL.Safety.rentArray_allocated_boolean_zero` proves that every in-bounds byte of a freshly allocated Boolean rental is zero.

Storing the C# literals `false` and `true` writes `0x00` and `0x01` respectively. A reused array can contain any mix of these values.
A raw write or a copy from noncanonical storage can also leave a byte such as `0xFF` in a retained array.
ECMA-335 treats a nonzero Boolean byte as true. .NET warns that Boolean operations can behave unreliably on representations outside `0` and `1`. [CLI Boolean storage](https://ecma-international.org/wp-content/uploads/ECMA-335_6th_edition_june_2012.pdf#page=319) and [Microsoft's Boolean representation guidance](https://learn.microsoft.com/en-us/dotnet/standard/unsafe-code/best-practices#21-bool---int-conversions).
A caller that needs canonical bytes on every rent must establish that property for external contents and all writes that reach reuse, or initialize the exposed range before use.
Equality between two non-null byrefs is unsupported when either names a returned rental.

For element types outside the model, the shared pool zeroes fresh arrays of classes and user-defined structs.
A fresh or retained-and-cleared `MyPersonalClass[]` contains `null` in every slot. Objects still referenced elsewhere keep their fields.
A fresh or retained-and-cleared array of a struct, including a `readonly struct`, contains `default(T)` in every slot. Each value-type field takes its default and each reference field is `null`. [C# default values](https://learn.microsoft.com/en-us/dotnet/csharp/language-reference/builtin-types/default-values).
Another borrower of the same shared pool can return its array without clearing it. A wrapper that promises default values on every handoff can initialize the range it exposes.

## Ownership and cleanup

Each successful Rent adds an obligation to `memory.pools.obligations`.
Return consumes that obligation and removes every read/write view of that rental, including views held through spans or byrefs.
The managed allocation remains live after Return.
Returning twice, returning an unrented array or using a different pool stops execution with a model protocol violation.

Use `CIL.Safety.PoolBalanced before after` as a method postcondition when the method must leave rental ownership unchanged.
It requires the same multiset of outstanding rental identities before and after the call, including any rentals the caller already owned.
Given `balanced : PoolBalanced before after` and `empty : before.pools.obligations = []`, `balanced.noOutstanding empty` proves that no rental remains outstanding at exit.
A method that deliberately transfers a rental to its caller needs a postcondition describing that transfer instead.
Omitting Return can still produce a correct value while leaving an outstanding obligation.
The postcondition checks cleanup on terminating paths.

A value contract should hold for every prior content of the rented buffer.
For example, the compiled `FinallyReturns` fills its rental with `37` before reading element zero, and its `finally` returns the rental cleared. [Compiled pooling example](../Examples/Assembly/ArrayPooling.cs).
The `arraypool` suite proves for arbitrary prior bytes that it returns `37` with divisor `1` and raises `DivideByZeroException` with divisor `0`.
Both exits leave no outstanding rental and every byte of the returned array zero.

`Return(array, clearArray: true)` clears the entire capacity when the pool retains the array.
The call narrows `clearArray` to a Boolean byte before testing whether it is nonzero.
A pool that discards it need not clear it, so this API does not guarantee secure erasure.
This follows the [ArrayPool.Return contract](https://learn.microsoft.com/dotnet/api/system.buffers.arraypool-1.return?view=net-11.0).

The `arraypool` suite checks compiled `try/finally` cleanup on ordinary returns, early returns, division exceptions and failed nested rentals.
Exceptional postconditions can inspect `invokeWithFaultState` and its `unwoundMemory`.
Borrower contracts are in `CIL.Safety.ArrayPoolContracts`, with clearing and preservation lemmas in `CIL.Safety.ArrayPoolLemmas`.
`CIL.Safety.PoolFrames` states what a rent and a return keep: all memory below the rental (`rentArray_below`, `returnArray_below`), the obligations with the rental added or removed (`rentArray_obligations`, `returnArray_obligations`, `Memory.WellFormed.obligations_returned`), and a loop frame (`LoopFrame.after_rent`, `LoopFrame.after_return`).
It also proves that frame entry, local stores, byte writes and frame exit keep the pool state (`enterFrame_pools`, `storeLocal_pools`, `write_pools`, `leaveFrame_pools`), for a contract stating that a method leaves its caller's pools as they were.
The loop tactics step pool calls whose results the context states and carry the frame across them; see [frame facts through a loop](PROOFS-BUFFERS.md#carry-frame-facts-through-a-loop).
Allocation correspondence is proved in `CIL.Safety.PoolRenaming`.

## Assumptions

Shared-pool bindings and runtime choices must describe the real execution, including the backing array's origin, prior contents and retention decision.
No argument or stored reference of the execution names an `allocated` or `supplied` backing array.
A `reused` outcome requires that no other borrower rented the array after this execution returned it. Otherwise the outcome is `supplied` with the bytes that borrower left.
When a caller supplies existing rentals, their lease records and byte views must describe the ownership at entry.
Their rental numbers may have gaps. A new rental takes a number above every recorded one, which `CIL.Safety.PoolState.number_lt_nextNumber` states.
`Memory.WellFormed` requires all recorded pool identities to lie below `nextIdentity`.
Memory equivalence includes pool state, and allocation renaming transports it along with the array storage.
Runtime-call correspondence may extend the allocation map when Rent creates a logical rental.
As with ordinary array allocation, proofs assume runtime allocation availability beyond the modeled length checks.
No other thread may access a rental while the verified borrower owns it.
The framework's pool implementation, scheduling and retention policy are outside the verification boundary.
