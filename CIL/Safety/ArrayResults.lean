import CIL.Safety.ArrayAllocation

/-!
# Calls that return a fresh reference-free array

`Array.Empty<T>()` and `ToArray` on a span push an array the method did not hold before.
The runtime returns one shared empty array per element type and allocates nothing for it.
The model gives each empty result a fresh logical identity, as it does for a zero-length rental.
Array values have no reference comparison, and an empty array yields only end pointers.
Comparing end pointers across allocations is unsupported, so no method observes the difference.
-/

namespace CIL.Safety

/-- The empty array `Array.Empty<T>()` returns for `element`. -/
def emptyArray (memory : Memory) (element : CIL.ArrayElement) :
    ExecutionResult (ArrayView × Memory) :=
  allocateArray memory element 0

/-- The array `ToArray` returns for the span `view` of `element`, with a copy of every byte.
    The span is read whole before the array exists, so each byte must be readable and initialized.
    An empty span gives an empty array. -/
def spanToArray (memory : Memory) (element : CIL.ArrayElement) (view : SpanView) :
    ExecutionResult (ArrayView × Memory) := do
  let _ ← checkedAt view.reference 0 (view.validate memory)
  if view.width != element.width then .error .invalidState else
  let bytes ← checkedAt view.reference (view.length * view.width) (view.bytes memory)
  let (array, allocated) ← allocateArray memory element view.length
  if view.length == 0 then return (array, allocated) else
  match array.reference with
  | .null => .error .invalidState
  | .address target =>
    let result ← checkedAt array.reference bytes.length (write allocated target bytes 1)
    return (array, result)

/-- The checked stack effect of `ToArray`: the span on top gives way to its fresh copy. -/
def spanToArrayInstruction (element : CIL.ArrayElement) (stack : List Value) (memory : Memory) :
    ExecutionResult (Memory × List Value) := do
  let .bufferSpan view :: rest := stack | .error .invalidState
  let (array, memory) ← spanToArray memory element view
  return (memory, .array array :: rest)

end CIL.Safety
