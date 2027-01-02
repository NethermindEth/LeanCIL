# Closed method instances and imported struct references

Read this page to export or import a contract for a closed generic method instance, or for a
method that takes references to a struct the library defines. It extends
[contract interfaces](CONTRACT-INTERFACES.md), which covers imports over primitive types.

Format 2 contract descriptors carry the exact closed signature, definition
signature, scoped type arguments and signature-scoped raw layout closure. These
fields participate in the canonical sidecar interface hash. Format 1 covers ordinary
primitive imports; generic instances and imported structs require format 2. A `Span<T>` or
`ReadOnlySpan<T>` parameter of a primitive integer `T` is recorded in `typedSignature` with
kind `span` and its element, and the caller passes it as one `.bufferSpan` value.

To extract an exported instance, select the generic definition and supply each
closed primitive integer argument in order:

```text
leancil extract Lib.dll 'Namespace.Library::Identity(T)' artifact --type-argument System.UInt64
```

The producer's [export manifest](CONSUMERS.md#publishing-verified-contracts) names the same
definition and arguments:

```json
{
  "method": "Namespace.Library::Identity(T)",
  "typeArguments": ["System.UInt64"],
  "artifact": "artifact",
  "contract": "Published.identity",
  "theorem": "Author.correctness"
}
```

The artifact records the definition, ordered arguments and specialized
entry. Export preparation, integrity checking and full verification reconstruct
the same selection. The specialization certificate checks substitution
of the raw method. Import identity includes the complete assembly, generic
instance and fully scoped arguments. An unlisted instance fails even if another
instance of its definition is exported.

App can forward managed references to a reference-free Lib struct, including
`in` and `out` parameters. The selected implementation must define that struct
and its nested aggregate dependencies directly. The interface contains their
ordered field types/names, scope, value-type encoding/base, layout kind, packing,
declared size and offsets. Import admission compares those values with the pinned
DLL metadata. It does not use Cecil's ambient resolver to approve an external
layout. By-value imported aggregates and direct external field access are not
supported.

App can also declare a local of such a struct and pass its address on, as
`Library.Copy(in source, out var middle); Library.Copy(in middle, out destination)`
does. The interface must publish the struct's whole layout closure with values
equal to the pinned DLL metadata, and a call bound in the same extraction must
carry that closure in its typed signature. The local is admitted only by
address: `ldloc`, `stloc`, `initobj` and field access through it are rejected, so
its bytes never cross the App's evaluation stack. The extractor never resolves an
external field, so `ldflda` on the local fails resolution; a zero-initialized
`Pair value = default` is rejected at its `initobj`. Its layouts join the App's layout table,
computed from the selected module, and `ImportedLocalLayoutsBound` in
`TranslationValid` requires each such entry to equal the selected layout of every
slot that publishes its identity. Imported entries supply no evidence for an
interface constraint.

The public catalog contains the layouts reached from the exported signature.
The extractor matches each referenced struct to a unique definition in the pinned
implementation by assembly, namespace and enclosing types. Export and import use
that definition for field offsets and alignment. Private layouts can occur before
or between the public entries in the implementation table. The generated
export audit kernel-checks `LayoutProjectionValid`, which reindexes nested
aggregate references, checks raw metadata equality and equates each public
computed layout with its selected implementation layout. The caller's required
`TranslationValid` evidence includes `ImportedLayoutsValid`: exact published and
selected metadata values, `LayoutsValid`, unique identities and complete typed
signature coverage. The raw layout algorithm and architecture rules
apply unchanged.

Default verification reports `imported-layouts` and `public-key-tokens` as `trusted`.
[Deep verification](CLI.md#deep-verification) checks each supported layout against its
TypeDef when every selected implementation is pinned under the digest its import records.
A struct that implements interfaces can have its physical layout reconfirmed. The slot
must carry an empty interface list. A conflicting row fails verification even if another
layout has unsupported fields. A missing implementation leaves the entire layout check
`not covered`.
For `public-key-tokens`, supply the target of each direct assembly reference of the selected
assembly and its pinned references. Lean compares carried AssemblyRef tokens with the
corresponding rows and derives the publisher token of each signed target from its key.
A missing target leaves this fact `not covered`.

The typed signature boundary rejects open types, generic declaring types, unsupported constraints, reference type arguments and recursively nested `modreq`/`modopt` nodes.
An extraction entry may be a member of a generic type, but such a member cannot be exported or imported.
The rejected modifiers include the `modreq(InAttribute)` that entry selection admits on `in` parameters of virtual members and on `ref readonly` returns, and the `modreq(IsExternalInit)` it admits on `init` accessor returns.
Contract methods are static and non-virtual, and C# emits the parameter and `init` modifiers only on virtual members, private explicit implementations and instance `init` accessors.
A static `ref readonly` method is refused at the boundary.
No exported or imported identity can therefore differ from another only in a
modifier. Ordinary in/out
definition flags are retained. A call-site
MemberRef does not encode all definition parameter flags; the checker compares
the actual call-site type encoding and the published flags with the selected
definition. Memory read/write permission and aliasing remain contract obligations.

Verification reports include typed signatures, public layout metadata and type
arguments beside the exact implementation hash. Normal
verification uses the published-certification trust boundary, and
[full verification](FULL_VERIFICATION.md) applies to typed imports too.
Typed imports add no method-summary axiom and no native proof evaluation.

A typed import gives the caller the callee's contract without its body. To extract the callee's
body instead, pass its DLL as a [pinned reference](CLI.md#extract-from-referenced-assemblies). A
typed import and a pinned reference are exclusive per assembly: a sidecar for a pinned assembly
is not discovered, and an explicit `--import` of a pinned assembly is rejected.

The repository's `exportstyped` suite checks these rules on SDK-built Lib/App assemblies,
including the rejected cases above; see [validation](VALIDATION.md).
