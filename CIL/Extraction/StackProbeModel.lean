import CIL.Extraction.ModelTable

/-!
# The stack probe

`RuntimeHelpers.TryEnsureSufficientExecutionStack` answers whether the current thread has stack
to spare. The model has no stack depth, so each call takes the next answer the caller supplies
(`PoolState.stackProbes`), and a proof about code that probes holds for either answer. The entry
stands for exactly that method reference under `call`.
-/

namespace CIL.Extraction

/-- `bool [System.Runtime]System.Runtime.CompilerServices.RuntimeHelpers::
    TryEnsureSufficientExecutionStack()`. -/
def stackProbeMethod : MethodRef :=
  { owner := .atom runtimeScope "System.Runtime.CompilerServices.RuntimeHelpers" .classType,
    name := name!"TryEnsureSufficientExecutionStack", hasThis := false, genericArity := 0,
    returnType := .primitive .boolean, parameters := [] }

/-- A `call` of the stack probe answers with the next supplied outcome. -/
def stackProbeEntry : ModelEntry :=
  .exact .call stackProbeMethod (stackProbeMethod.signature 0) .stackProbe

end CIL.Extraction
