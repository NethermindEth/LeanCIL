import CIL.Extraction.IntegerMath

/-! Runtime models for System.Math division with remainder and double-width multiplication. -/

namespace CIL.Extraction

/-- The layout identity of a value tuple of `arity` runtime integers, including every argument's
    scope. -/
def integerTupleIdentity (arity : Nat) (element : String) : String :=
  let argument := spelled! "{runtimeScope}::{element}"
  spelled!
    "{runtimeScope}::System.ValueTuple`{arity}<{",".intercalate (List.replicate arity argument)}>"

/-- Exactly the requested tuple arity. One extra field rules out even a very large row. -/
private def tupleFieldCount {α : Type} : Nat → List α → Bool
  | 0, [] => true
  | arity + 1, _ :: rest => tupleFieldCount arity rest
  | _, _ => false

/-- The bounded arity check agrees with counting the whole list, including malformed rows. -/
private theorem tupleFieldCount_eq {α : Type} (arity : Nat) (fields : List α) :
    tupleFieldCount arity fields = (fields.length == arity) := by
  induction arity generalizing fields with
  | zero => cases fields <;> rfl
  | succ arity ih =>
    cases fields with
    | nil => rfl
    | cons _ rest => exact (ih rest).trans (Bool.eq_iff_iff.mpr (by simp))
#print axioms tupleFieldCount_eq

/-- A closed tuple of `arity` items of `element`, with item `i` at offset `i * width` and the
    auto-layout instance size and field alignment: the layout CoreCLR gives a value tuple whose
    items share one width. -/
def integerTupleResult (environment : CallLayouts) (type : TypeExpr)
    (element : PrimitiveType) (width arity : Nat) : Bool :=
  match type with
  | .aggregate identity index =>
    let validRaw := (layoutAt? environment.indexedRaw index).any fun raw =>
      raw.identity == identity && raw.packing <= 0 && tupleFieldCount arity raw.fields &&
        element.fieldType?.any fun kind => raw.fields.all (·.type == kind)
    identity == integerTupleIdentity arity element.display && validRaw &&
      (layoutAt? environment.layouts index).any fun entry =>
        entry.alignment == min (autoInstanceSize (arity * width)) 8 &&
          entry.layout.size == autoInstanceSize (arity * width) &&
          tupleFieldCount arity entry.layout.fields &&
          entry.layout.fields.zipIdx.all fun (field, position) =>
            field.offset == position * width && field.width == width && !field.aggregate
  | _ => false

/-- Each form determines the result representation and whether the last parameter is byref. -/
private inductive Form where
  | tuple | remainderOut | product | productOut | product128
  deriving DecidableEq

/-- The scalar intrinsic or checked out-parameter write for a declared overload. -/
private def Form.model (form : Form) (width : Nat) (signed : Bool) : RuntimeModel :=
  match form with
  | .tuple => .intrinsic (.scalar (.divRem width signed)) 2
  | .remainderOut => .memory (.divRemOut width)
  | .product => .intrinsic (.scalar (.bigMul32 signed)) 2
  | .productOut => .memory (.bigMul64 signed)
  | .product128 => .intrinsic (.scalar (.int128 .bigMul)) 2

/-- One concrete declaration, including the environment-local index of a tuple result. -/
private def arithmeticRow (name : String) (form : Form) (element : PrimitiveType) (width : Nat)
    (signed : Bool) : ModelOverload :=
  let word := TypeExpr.primitive element
  let out := form == .remainderOut || form == .productOut
  let parameters := if out then [word, word, .byref word] else [word, word]
  let resultType : PrimitiveType := match form with
    | .product => if signed then .int64 else .uint64
    | _ => element
  let spelled := element.display
  let result := match form with
    | .tuple => spelled! "System.ValueTuple`2<{spelled},{spelled}>"
    | .product128 => "System.Int128"
    | _ => resultType.display
  let argumentNames := if out then spelled! "{spelled},{spelled},{spelled}&"
    else spelled! "{spelled},{spelled}"
  let target := spelled! "{runtimeScope}::{result} System.Math::{name}({argumentNames})"
  let returns := fun (type : TypeExpr) => match form, type with
    | .tuple, .aggregate identity _ => identity == integerTupleIdentity 2 spelled
    | .tuple, _ => false
    | .product128, _ => type == int128Type
    | _, _ => type == .primitive resultType
  -- These declarations are non-generic, so their raw types equal the selected closed types.
  { operand := .external (fun method => method.signature 0) name (fun _ => some target)
    accepts := fun method => !method.hasThis && method.genericArity == 0 &&
      method.methodArguments.isEmpty && method.parameters == parameters &&
      returns method.returnType
    resolve := fun reader method =>
      if form != .tuple || integerTupleResult reader method.returnType element (width / 8) 2
      then some (form.model width signed) else none }

/-- The twelve division and five multiplication declarations on the runtime Math owner. -/
def wideArithmeticEntries : List ModelEntry :=
  let owner := TypeExpr.atom runtimeScope "System.Math" .classType
  let division := arithmeticRow "DivRem"
  let multiply := arithmeticRow "BigMul"
  [{ opcode := .call, owner, name := name!"DivRem", ownsName := true
     overloads := (mathIntegers.map fun (type, width, signed) => division .tuple type width signed)
       ++ [division .remainderOut .int32 32 true, division .remainderOut .int64 64 true] },
   { opcode := .call, owner, name := name!"BigMul", ownsName := true
     overloads := [multiply .product .int32 32 true, multiply .product .uint32 32 false,
       multiply .productOut .int64 64 true, multiply .productOut .uint64 64 false,
       multiply .product128 .int64 64 true] }]

/-- Every admitted arithmetic overload runs an intrinsic or a checked memory operation. -/
theorem wideArithmeticEntries_yields {property : RuntimeModel → Prop}
    (intrinsic : ∀ operation argc, property (.intrinsic operation argc))
    (memory : ∀ operation, property (.memory operation)) :
    ∀ entry ∈ wideArithmeticEntries, entry.Yields property := by
  intro entry listed reader method model found
  obtain ⟨row, selected, resolved⟩ := Option.bind_eq_some_iff.mp found
  have member := ModelEntry.select?_mem selected
  have holds (name form element width signed)
      (produced : (arithmeticRow name form element width signed).resolve reader method =
        some model) : property model := by
    simp only [arithmeticRow] at produced
    split at produced
    · cases produced
      cases form <;> first | exact intrinsic _ _ | exact memory _
    · contradiction
  simp only [wideArithmeticEntries, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl <;>
    simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at member
  · rcases member with ⟨⟨_, _, _⟩, _, rfl⟩ | rfl | rfl <;> apply holds _ _ _ _ _ resolved
  · rcases member with rfl | rfl | rfl | rfl | rfl <;> apply holds _ _ _ _ _ resolved

#print axioms wideArithmeticEntries_yields

end CIL.Extraction
