import CIL.Extraction.IntegerMath

/-!
# Truncating integer conversions

`T.CreateTruncating<S>(S)` between the primitive integer types is modelled by a scalar intrinsic.
It wraps the source value to the target width. `char` converts as a 16-bit unsigned integer.
Each integer type that declares the method has one entry.
`INumberBase<T>` has one more, for the slot a call under `constrained. T` names.
That entry resolves to the conversion `T` itself runs.
A resolve gives a model only to a static reference instantiated at one integer type `S`.
The reference takes `S` and returns the target type.
-/

namespace CIL.Extraction

/-- The integer types `CreateTruncating` converts between: the math integers and `char`.
    Each has its width in bits and its signedness. -/
def truncatingIntegers : List (PrimitiveType × Nat × Bool) :=
  mathIntegers ++ [(.char, 16, false)]

/-- The generic declaration `T CreateTruncating<TOther>(TOther)` on the integer type `target`. -/
def truncatingDeclaration (target : TypeExpr) : OpenSignature :=
  { convention := 0x10, returnType := target, parameters := [.parameter 0] }

/-- The conversion a call of `method` runs as `CreateTruncating` declared by the integer type
    `target` of `width` bits and `signed`ness, from the primitive integer it is instantiated at. -/
def truncatingOperation (target : TypeExpr) (width : Nat) (signed : Bool) (method : MethodRef) :
    Option ScalarIntrinsic := do
  if method.hasThis || method.genericArity != 1 then none
  let [source] := method.methodArguments | none
  if method.parameters != [source] || method.returnType != target then none
  let .primitive primitive := source | none
  let (sourceWidth, sourceSigned) ← truncatingIntegers.lookup primitive
  some (.createTruncating sourceWidth sourceSigned width signed)

/-- The model of that call: the conversion's scalar intrinsic on its one argument. -/
def truncatingModel (target : TypeExpr) (width : Nat) (signed : Bool) (method : MethodRef) :
    Option RuntimeModel :=
  (truncatingOperation target width signed method).map fun operation =>
    .intrinsic (.scalar operation) 1

/-- The model of a call of `INumberBase<self>.CreateTruncating` for an integer primitive `self`.
    It is the conversion `self` runs for its own `CreateTruncating`. -/
def numberBaseTruncatingModel (method : MethodRef) : Option RuntimeModel :=
  (numberBaseSelf method.owner).bind fun self =>
    (truncatingIntegers.lookup self).bind fun integer =>
      truncatingModel (.primitive self) integer.1 integer.2 method

/-- The `call` entries of `CreateTruncating` on each primitive integer type that declares it.
    The entry of the method as `INumberBase<TSelf>` declares it comes last. -/
def truncatingEntries : List ModelEntry :=
  (mathIntegers.map fun (primitive, width, signed) =>
    let target := TypeExpr.primitive primitive
    .single .call target name!"CreateTruncating"
      (.declaration (· == truncatingDeclaration target))
      (fun _ => truncatingModel target width signed)) ++
    [.single .call numberBaseHead name!"CreateTruncating"
      (.declaration (· == createTruncatingDeclaration)) (fun _ => numberBaseTruncatingModel)]

/-- Every model a truncating conversion entry resolves is an intrinsic, so a property every
    intrinsic model has holds of them. -/
theorem truncatingEntries_yields {property : RuntimeModel → Prop}
    (intrinsic : ∀ operation argc, property (.intrinsic operation argc)) :
    ∀ entry ∈ truncatingEntries, entry.Yields property := by
  intro entry member environment method model found
  simp only [truncatingEntries, List.mem_append, List.mem_map, List.mem_singleton] at member
  rcases member with ⟨⟨primitive, width, signed⟩, _, rfl⟩ | rfl
  · simp only [ModelEntry.resolve_single, truncatingModel] at found
    obtain ⟨operation, _, rfl⟩ := Option.map_eq_some_iff.mp found
    exact intrinsic _ _
  · simp only [ModelEntry.resolve_single, numberBaseTruncatingModel] at found
    obtain ⟨self, _, found⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨integer, _, found⟩ := Option.bind_eq_some_iff.mp found
    unfold truncatingModel at found
    obtain ⟨operation, _, rfl⟩ := Option.map_eq_some_iff.mp found
    exact intrinsic _ _

#print axioms truncatingEntries_yields

end CIL.Extraction
