import CIL.Extraction.WideArithmetic

/-!
# Value tuple constructors

`newobj` of the item-wise constructor of `ValueTuple<T, T>` or `ValueTuple<T, T, T>`, for a
runtime integer `T`, pushes the tuple holding its arguments and zeroed padding. The constructor
is modelled only where the checked layout places the items in declaration order at multiples of
their width, as CoreCLR's auto layout does for items of one width, and has CoreCLR's auto-layout
instance size; other tuples have no model.
-/

namespace CIL.Extraction

/-- The arities whose item-wise constructors are modelled. -/
def valueTupleConstructorArities : List Nat := [2, 3]

/-- `.ctor(!0, ..., !n)`, the open declaration of a tuple's item-wise constructor. -/
private def declared (arity : Nat) : OpenSignature :=
  ⟨0x20, .void, (List.range arity).map .ownerParameter⟩

/-- The constructor of the tuple of `arity` items of `element`, `width` bits wide. -/
private def constructorRow (arity : Nat) (element : PrimitiveType) (width : Nat) :
    ModelOverload :=
  let spelled := element.display
  let items := ",".intercalate (List.replicate arity spelled)
  let parameters := ",".intercalate ((List.range arity).map (spelled! "!{·}"))
  let target :=
    spelled! "{runtimeScope}::System.Void System.ValueTuple`{arity}<{items}>::.ctor({parameters})"
  { operand := .external (fun _ => declared arity) ".ctor" (fun _ => some target)
    accepts := fun method => method.hasThis && method.genericArity == 0 &&
      method.methodArguments.isEmpty && method.returnType == .void &&
      method.parameters == List.replicate arity (.primitive element)
    resolve := fun reader method =>
      if integerTupleResult reader method.owner element (width / 8) arity then
        let size := autoInstanceSize (arity * (width / 8))
        some (.intrinsic (.scalar (.valueTuple width arity size)) arity)
      else none }

/-- One entry per arity and runtime integer, filed under the tuple's identity. -/
def valueTupleEntries : List ModelEntry :=
  valueTupleConstructorArities.flatMap fun arity => mathIntegers.map fun (element, width, _) =>
    { opcode := .newobj, owner := .aggregate (integerTupleIdentity arity element.display) 0,
      name := name!".ctor", overloads := [constructorRow arity element width] }

/-- A tuple constructor emits the same size that its layout check requires. -/
theorem valueTupleEntries_resolve {entry : ModelEntry} (listed : entry ∈ valueTupleEntries)
    {reader : CallLayouts} {method : MethodRef} {model : RuntimeModel}
    (found : entry.resolve reader method = some model) :
    ∃ element width arity,
      integerTupleResult reader method.owner element (width / 8) arity = true ∧
      model = .intrinsic (.scalar (.valueTuple width arity
        (autoInstanceSize (arity * (width / 8))))) arity := by
  obtain ⟨row, selected, resolved⟩ := Option.bind_eq_some_iff.mp found
  simp only [valueTupleEntries, List.mem_flatMap, List.mem_map] at listed
  obtain ⟨arity, _, ⟨element, width, signed⟩, _, rfl⟩ := listed
  have member := ModelEntry.select?_mem selected
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  subst member
  simp only [constructorRow] at resolved
  split at resolved
  · cases resolved
    exact ⟨element, width, arity, by assumption, rfl⟩
  · contradiction

#print axioms valueTupleEntries_resolve

/-- Every admitted tuple constructor runs a scalar intrinsic. -/
theorem valueTupleEntries_yields {property : RuntimeModel → Prop}
    (intrinsic : ∀ operation argc, property (.intrinsic operation argc)) :
    ∀ entry ∈ valueTupleEntries, entry.Yields property := by
  intro entry listed reader method model found
  obtain ⟨_, _, _, _, rfl⟩ := valueTupleEntries_resolve listed found
  exact intrinsic _ _

#print axioms valueTupleEntries_yields

end CIL.Extraction
