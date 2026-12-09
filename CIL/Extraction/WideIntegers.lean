import CIL.Extraction.WideArithmetic

/-!
# Int128 operator models

The `System.Int128` operators `+`, `-` and `>>`, its conversions to and from `long`, and
`long.CreateTruncating<Int128>`, each modelled by its `Int128` scalar intrinsic. An `Int128`
is held as the `v128` of its 16 little-endian bytes, which is how the runtime stores it on every
admitted profile. `Math.BigMul(long, long)`, which returns an `Int128`, is an overload of the
wide arithmetic family. Each entry stands for exactly one closed reference under `call`.
-/

namespace CIL.Extraction

/-- `System.Int64`, the other operand of the conversions. -/
private def longType : TypeExpr := .primitive .int64

/-- The static operator `name` of `Int128` taking `parameters` and returning `returnType`. -/
private def operatorMethod (name : MetadataName) (returnType : TypeExpr)
    (parameters : List TypeExpr) : MethodRef :=
  { owner := int128Type, name, hasThis := false, genericArity := 0, returnType, parameters }

/-- The entry of a non-generic operator, run as the `Int128` intrinsic `operation`. -/
private def operatorEntry (name : MetadataName) (returnType : TypeExpr)
    (parameters : List TypeExpr) (operation : WideInteger) : ModelEntry :=
  let method := operatorMethod name returnType parameters
  .exact .call method (method.signature 0) (.intrinsic (.scalar (.int128 operation))
    parameters.length)

/-- `long Int64.CreateTruncating<Int128>(Int128)`, as a call site instantiates it. -/
def createTruncatingMethod : MethodRef :=
  { owner := longType, name := name!"CreateTruncating", hasThis := false, genericArity := 1,
    returnType := longType, parameters := [int128Type], methodArguments := [int128Type] }

/-- The generic declaration `long CreateTruncating<TOther>(TOther)`. -/
def createTruncatingSignature : OpenSignature :=
  { convention := 0x10, returnType := longType, parameters := [.parameter 0] }

/-- The `Int128` operator and conversion entries. -/
def wideIntegerEntries : List ModelEntry :=
  [operatorEntry name!"op_Addition" int128Type [int128Type, int128Type] .add,
    operatorEntry name!"op_Subtraction" int128Type [int128Type, int128Type] .subtract,
    operatorEntry name!"op_RightShift" int128Type [int128Type, .primitive .int32] .shiftRight,
    operatorEntry name!"op_Explicit" longType [int128Type] .truncate,
    operatorEntry name!"op_Implicit" int128Type [longType] .widen,
    .exact .call createTruncatingMethod createTruncatingSignature
      (.intrinsic (.scalar (.int128 .truncate)) 1)]

/-- Every model an `Int128` entry resolves is an intrinsic, so a property every intrinsic model
    has holds of them. -/
theorem wideIntegerEntries_yields {property : RuntimeModel → Prop}
    (intrinsic : ∀ operation argc, property (.intrinsic operation argc)) :
    ∀ entry ∈ wideIntegerEntries, entry.Yields property := by
  simp only [wideIntegerEntries, operatorEntry, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, ModelEntry.exact_yields]
  exact ⟨intrinsic _ _, intrinsic _ _, intrinsic _ _, intrinsic _ _, intrinsic _ _,
    intrinsic _ _⟩

#print axioms wideIntegerEntries_yields

end CIL.Extraction
