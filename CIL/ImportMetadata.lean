import CIL.TypeExpr
import CIL.Extraction.Layout

/-!
# Import metadata

The signature and value-type layouts recorded for an imported call, and the checks that
decide whether a call to another assembly can be admitted: only primitive integer types, spans
of them, and byrefs to primitives or to catalogued layouts, may cross the boundary.
-/

namespace CIL.Extraction

/-- Exact closed metadata at an imported call; aggregate table indices are not public
    identities. -/
structure ImportSignature where
  owner : TypeExpr
  name : String
  arguments : List TypeExpr
  returnType : TypeExpr
  parameters : List TypeExpr
  deriving DecidableEq, Repr

/-- Published metadata and the independently selected DLL's metadata are checked as
    values. -/
structure ImportLayoutCatalog where
  published : List RawLayout := []
  actual : List RawLayout := []
  computed : Array ComputedLayout := #[]
  deriving DecidableEq, Repr

/-- Whether a type is one of the .NET 11 `System.Runtime` integer primitives (including
    `bool`, `char` and the native integers). -/
def importPrimitive : TypeExpr → Bool
  | .primitive type => type.fieldType?.isSome
  | _ => false

/-- Whether a type is `Span<T>` or `ReadOnlySpan<T>` of a primitive `T`, which crosses the
    boundary as one span value. -/
def importSpan : TypeExpr → Bool
  | .apply (.constructor scope name) element =>
    scope == runtimeScope && (name == "System.Span`1" || name == "System.ReadOnlySpan`1") &&
      importPrimitive element
  | _ => false

/-- Whether a parameter type may cross the import boundary: a primitive, a span of a
    primitive, or a byref to a primitive or to a value type whose layout is in `layouts`. -/
def importParameter (layouts : List RawLayout) : TypeExpr → Bool
  | .byref (.primitive type) => importPrimitive (.primitive type)
  | .byref (.atom scope name .valueType) =>
    layouts.any (fun layout => layout.identity == scope ++ "::" ++ name)
  | type => importPrimitive type || importSpan type

/-- Whether an imported call can be admitted: a named owner type, a nonempty method name,
    primitive arguments, a `void` or primitive return and admissible parameters. -/
def ImportSignature.supported (signature : ImportSignature) (layouts : List RawLayout) : Bool :=
  (match signature.owner with | .atom .. | .primitive _ => true | _ => false) &&
  !signature.name.isEmpty && signature.arguments.all importPrimitive &&
  (signature.returnType == .void || importPrimitive signature.returnType) &&
  signature.parameters.all (importParameter layouts)

/-- The published layouts equal the actual DLL's, are valid for `architecture`, and have
    distinct nonempty identities. -/
def ImportLayoutCatalog.Valid (catalog : ImportLayoutCatalog) (architecture : Architecture) :
    Prop :=
  catalog.published = catalog.actual ∧ LayoutsValid catalog.actual catalog.computed architecture ∧
  catalog.actual.all (fun layout => !layout.identity.isEmpty) = true

instance (catalog : ImportLayoutCatalog) (architecture : Architecture) :
    Decidable (catalog.Valid architecture) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

theorem ImportLayoutCatalog.Valid.metadata {catalog : ImportLayoutCatalog}
    {architecture : Architecture} (valid : catalog.Valid architecture) :
    catalog.published = catalog.actual := valid.1

theorem ImportLayoutCatalog.Valid.layouts {catalog : ImportLayoutCatalog}
    {architecture : Architecture} (valid : catalog.Valid architecture) :
    LayoutsValid catalog.actual catalog.computed architecture := valid.2.1

#print axioms ImportLayoutCatalog.Valid.metadata
#print axioms ImportLayoutCatalog.Valid.layouts
end CIL.Extraction
