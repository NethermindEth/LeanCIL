import CIL.Extraction.IntegerMath

/-!
# Truncating integer conversions

`T.CreateTruncating<S>(S)` between the primitive integer types, as each of them declares it, is
modelled by the scalar intrinsic that wraps the source value to the target width. Each target type
has one entry. Its resolve gives a model only to a static reference instantiated at one primitive
integer type `S`, taking `S` and returning the target type.
-/

namespace CIL.Extraction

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
  let (sourceWidth, sourceSigned) ← mathIntegers.lookup primitive
  some (.createTruncating sourceWidth sourceSigned width signed)

/-- The model of that call: the conversion's scalar intrinsic on its one argument. -/
def truncatingModel (target : TypeExpr) (width : Nat) (signed : Bool) (method : MethodRef) :
    Option RuntimeModel :=
  (truncatingOperation target width signed method).map fun operation =>
    .intrinsic (.scalar operation) 1

/-- The `call` entries of `CreateTruncating` on each primitive integer type. -/
def truncatingEntries : List ModelEntry :=
  mathIntegers.map fun (primitive, width, signed) =>
    let target := TypeExpr.primitive primitive
    .single .call target name!"CreateTruncating"
      (.declaration (· == truncatingDeclaration target))
      (fun _ => truncatingModel target width signed)

/-- Every model a truncating conversion entry resolves is an intrinsic, so a property every
    intrinsic model has holds of them. -/
theorem truncatingEntries_yields {property : RuntimeModel → Prop}
    (intrinsic : ∀ operation argc, property (.intrinsic operation argc)) :
    ∀ entry ∈ truncatingEntries, entry.Yields property := by
  intro entry member environment method model found
  simp only [truncatingEntries, List.mem_map] at member
  obtain ⟨⟨primitive, width, signed⟩, _, rfl⟩ := member
  simp only [ModelEntry.resolve_single, truncatingModel] at found
  obtain ⟨operation, _, rfl⟩ := Option.map_eq_some_iff.mp found
  exact intrinsic _ _

#print axioms truncatingEntries_yields

end CIL.Extraction
