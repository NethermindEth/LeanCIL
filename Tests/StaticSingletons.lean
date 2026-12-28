import CIL.Extraction.StaticValues
import CIL.Safety.StaticBindings

/-!
# Direct getters of fieldless closed generic singletons

The scenarios run the checked getter twice and vary the caller's slot independently of its type.
-/

namespace Tests.StaticSingletons
open CIL CIL.Extraction CIL.Safety

/-- The class as it occurs in a signature before substitution. -/
private def generic : TypeExpr := .apply (.objectConstructor "Fixture" "Token`1") (.parameter 0)

/-- Distinct fields may hold instances of the same closed type. -/
private def field (identity : Nat) (argument : TypeExpr) : StaticDescriptor where
  identity := identity
  field := {
    owner := .object "Fixture" "Holder"
    index := identity
    type := (substituteType [argument] generic).getD .void
    name := name!"Instance" }
  bytes := List.replicate objectFieldSlot 0
  opaqueValue := true

/-- Two slots with equal class types and a third with a different type argument. -/
private def fields : List StaticDescriptor :=
  [field 0 (.atom "Fixture" "First" .valueType), field 1 (.atom "Fixture" "First" .valueType),
    field 2 (.atom "Fixture" "Second" .valueType)]

/-- The direct getter of one of the three slots. -/
private def getter (descriptor : StaticDescriptor) : Method where
  code := [.ldsfld descriptor.field, .ret]
  locals := []
  returnsValue := true
  declared := { returnType := descriptor.field.type }
  staticSites := [(0, descriptor)]

/-- Caller slots hold objects 1, 3 and 5, initially distinct and non-null. -/
private def memory : Safety.Memory := .boundStaticSingletons fields

/-- Read the first field twice across invocations, then the other two in the resulting memory. -/
private def reads : Option (List Safety.Value) := do
  let program := fields.map getter
  let (next, first) ← (invoke program 8 0 [] memory).toOption
  let (next, again) ← (invoke program 8 0 [] next).toOption
  let (next, sameClass) ← (invoke program 8 1 [] next).toOption
  let (_, otherClass) ← (invoke program 8 2 [] next).toOption
  return first ++ again ++ sameClass ++ otherClass

/-- Repeated calls preserve identity. Distinct slots retain distinct non-null identities. -/
theorem stable_distinct :
    reads = some [.object (.address ⟨1, 0⟩), .object (.address ⟨1, 0⟩),
      .object (.address ⟨3, 0⟩), .object (.address ⟨5, 0⟩)] := by decide +kernel
#print axioms stable_distinct

/-- The first field's getter, used to vary one binding at a time. -/
private def first : StaticDescriptor := field 0 (.atom "Fixture" "First" .valueType)

/-- A binding that directs the first slot to the given managed reference. -/
private def redirect (reference : ManagedReference) : Safety.Memory :=
  { memory with slots := fun id offset =>
      if id == 0 then reference else memory.slots id offset }

/-- Invalid bindings cannot produce a successful invocation. -/
private def refused (caller : Safety.Memory) : Bool :=
  (invoke [getter first] 8 0 [] caller).toOption.isNone

example : refused initializerMemory := by decide +kernel
example : refused (redirect .null) := by decide +kernel
example : refused (redirect (.address ⟨1, 1⟩)) := by decide +kernel
example : refused (redirect (.address ⟨7, 0⟩)) := by decide +kernel
example : refused (redirect (.address ⟨3, 0⟩)) := by decide +kernel
example : refused (.boundStaticSingletons [field 0 (.atom "Fixture" "Second" .valueType)]) :=
  by decide +kernel
example : refused { memory with
    allocations := fun id => (memory.allocations id).map fun allocation =>
      if id == 1 then { allocation with live := false } else allocation } := by decide +kernel

example : StaticValuesValid (fields.map getter) := by decide +kernel
example : ¬ StaticValuesValid [getter { first with opaqueValue := false }] := by decide +kernel
example : ¬ StaticValuesValid [getter { first with scalar := some false }] := by decide +kernel
example : ¬ StaticValuesValid [getter { first with bytes := [0] }] := by decide +kernel
example : ¬ StaticValuesValid [getter { first with bytes := List.replicate objectFieldSlot 1 }] :=
  by decide +kernel
example : ¬ StaticValuesValid [getter (field 0 (.parameter 0))] := by decide +kernel
example : ¬ StaticValuesValid [getter (field 0 (.atom "Foreign" "First" .valueType))] :=
  by decide +kernel

end Tests.StaticSingletons
