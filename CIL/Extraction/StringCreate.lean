import CIL.CallSite
import CIL.MethodPointers
import CIL.Extraction.TypeStorage

/-!
# `String.Create`

`String.Create<TState>(int, TState, SpanAction<char, TState>)` creates a string.
A callback then fills it.
`stringCreateCallback?` recognizes the call and gives the callback's signature.
A call linked to its callbacks runs it (`CIL.Safety.stringCreateStep`).
-/

namespace CIL.Extraction

/-- System.Runtime's `System.String`, the owner and result of `String.Create`. -/
def stringOwnerType : TypeExpr := .object runtimeScope "System.String"

/-- `System.Span<char>`, the writable view of the new string's characters. -/
def charSpanType : TypeExpr :=
  .apply (.constructor runtimeScope "System.Span`1") (.primitive .char)

/-- `System.Buffers.SpanAction<char, state>`, the delegate `String.Create` invokes. -/
def charSpanActionType (state : TypeExpr) : TypeExpr :=
  let action := TypeExpr.objectConstructor runtimeScope "System.Buffers.SpanAction`2"
  .apply (.apply action (.primitive .char)) state

/-- `String.Create<state>(int, state, SpanAction<char, state>)` as a call site instantiates it. -/
def stringCreateMethod (state : TypeExpr) : MethodRef :=
  { owner := stringOwnerType, name := name!"Create", hasThis := false, genericArity := 1,
    returnType := stringOwnerType,
    parameters := [.primitive .int32, state, charSpanActionType state],
    methodArguments := [state] }

/-- The signature of the callback that `String.Create` invokes, when `method` is that call.
    The callback takes a writable character span and the state.
    Any other method gives `none`. -/
def stringCreateCallback? (method : MethodRef) : Option ManagedSignature := do
  let [state] := method.methodArguments | none
  guard (method == stringCreateMethod state)
  return ⟨.void, [callableType charSpanType, callableType state]⟩

/-- A call that takes a callback is `String.Create`: it takes a length, a state and an action. -/
theorem stringCreateCallback_argumentCount {method : MethodRef} {callback : ManagedSignature}
    (found : stringCreateCallback? method = some callback) : method.argumentCount = 3 := by
  unfold stringCreateCallback? at found
  split at found
  · rename_i state _
    by_cases same : method = stringCreateMethod state
    · subst same
      rfl
    · simp only [same, beq_iff_eq, guard, ite_false] at found
      cases found
  · cases found

#print axioms stringCreateCallback_argumentCount

end CIL.Extraction
