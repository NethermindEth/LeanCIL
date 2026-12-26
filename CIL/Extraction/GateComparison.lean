import CIL.Extraction.Translation

/-!
# Semantic program comparison for proof gates

Normalizes extracted raw and decoded methods for `leancil gates` program comparison (`same`,
`renamed`, `different`). Two extractions compare equal when they have the same decoded execution
semantics and program call graph, ignoring non-semantic packaging metadata:
- each method's own metadata token, declaring owner, visibility attributes and implementation flags
  (such as `AggressiveInlining`);
- callee metadata tokens and local callee names at call sites whose link targets a method within
  the extracted program (since the link table identifies the callee by program index and the
  callee's own body is compared in program order), and at unreachable sites decoded to `unadmitted`;
- the tested assembly's scope and version where spelled into type expressions, layouts and static
  field identities (while preserving distinct runtime/external scopes and program-wide static
  aliasing);
- struct layout metadata that execution semantics never read (`explicit`, `auto`, `declaredSize`,
  `interfaces`, `generic`, `declaration`, `genericArguments`, and field `offset` declarations),
  while retaining every computed layout offset/size/alignment, field storage type and `byRefLike`.
-/

namespace CIL.Extraction.GateComparison

open CIL
open CIL.Extraction

/-- Canonical placeholder replacing the tested assembly's own scope string. -/
private def localScopePlaceholder : String := "<local>"

/-- Canonical placeholder replacing the tested assembly's own `AssemblyName`. -/
private def localAssemblyPlaceholder : AssemblyName :=
  { name := name!"<local>", version := ⟨0, 0, 0, 0⟩, culture := name!"", publicKeyToken := none }

/-- Extract the assembly scope prefix before the first `::` of a scoped owner identity. -/
private def scopeOfOwner (owner : String) : Option String :=
  match owner.splitOn "::" with
  | scope :: _ :: _ => if scope.isEmpty then none else some scope
  | _ => none

/-- Deduplicate non-empty strings while preserving order. -/
private def dedupStrings (items : List String) : List String :=
  items.foldl (fun acc item => if item.isEmpty || acc.contains item then acc else acc ++ [item]) []

/-- Collect the distinct local assembly scopes from all local raw methods of a program. -/
def localScopesOf (raws : List (Option RawMethod)) : List String :=
  dedupStrings (raws.filterMap fun entry => entry.bind fun raw => scopeOfOwner raw.owner)

/-- Collect the distinct `StaticDescriptor.identity` values in deterministic program order. -/
def staticIdsOf (methods : List Method) : List Nat :=
  methods.foldl (init := []) fun acc method =>
    method.staticSites.foldl (init := acc) fun seen (_, desc) =>
      if seen.contains desc.identity then seen else seen ++ [desc.identity]

/-- Map a static field identity to its program-wide ordinal, preserving exact aliasing across sites
    while ignoring assembly-version hashes. -/
private def normalizeStaticId (staticIds : List Nat) (id : Nat) : Nat :=
  match staticIds.findIdx? (· == id) with
  | some idx => idx
  | none => id

/-- Replace a scope string with the canonical local placeholder when it belongs to `localScopes`. -/
private def normScope (localScopes : List String) (scope : String) : String :=
  if localScopes.contains scope then localScopePlaceholder else scope

/-- Replace every occurrence of a local assembly scope inside a scoped text string. -/
private def normScopedText (localScopes : List String) (text : String) : String :=
  localScopes.foldl (fun acc scope => acc.replace scope localScopePlaceholder) text

/-- Whether a scoped type identity belongs to one of the tested local assemblies. -/
private def isLocalIdentity (localScopes : List String) (identity : String) : Bool :=
  localScopes.any fun scope => identity.startsWith (scope ++ "::")

/-- Canonical identity for a struct layout at `index`: local structs are identified by layout index
    (their computed layout and field types are compared directly), while runtime/external structs
    keep their full identity with any local generic-argument scopes normalized. -/
private def normLayoutIdentity (localScopes : List String) (index : Nat)
    (identity : String) : String :=
  if isLocalIdentity localScopes identity then
    s!"{localScopePlaceholder}#{index}"
  else
    normScopedText localScopes identity

/-- Normalize a `TypeIdentity` (used by enums) when its defining assembly is local. -/
private def normTypeIdentity (localScopes : List String) (id : TypeIdentity) : TypeIdentity :=
  match assemblyScope? id.assembly with
  | some scope =>
    if localScopes.contains scope then { id with assembly := localAssemblyPlaceholder } else id
  | none => id

/-- Normalize local assembly scopes in a `TypeExpr`, keeping runtime and external types exact. -/
def normTypeExpr (localScopes : List String) : TypeExpr → TypeExpr
  | .void => .void
  | .primitive p => .primitive p
  | .atom scope name kind => .atom (normScope localScopes scope) name kind
  | .spelledModified scope spelling =>
    .spelledModified (normScope localScopes scope) (normScopedText localScopes spelling)
  | .aggregate identity index => .aggregate (normLayoutIdentity localScopes index identity) index
  | .enum id storage => .enum (normTypeIdentity localScopes id) storage
  | .parameter index => .parameter index
  | .ownerParameter index => .ownerParameter index
  | .byref element => .byref (normTypeExpr localScopes element)
  | .pointer element => .pointer (normTypeExpr localScopes element)
  | .array element => .array (normTypeExpr localScopes element)
  | .functionPointer result parameters convention hasThis explicitThis =>
    .functionPointer (normTypeExpr localScopes result) (normTypeExpr localScopes parameters)
      convention hasThis explicitThis
  | .signatureParameter head tail =>
    .signatureParameter (normTypeExpr localScopes head) (normTypeExpr localScopes tail)
  | .constructor scope name => .constructor (normScope localScopes scope) name
  | .objectConstructor scope name => .objectConstructor (normScope localScopes scope) name
  | .apply constructor argument =>
    .apply (normTypeExpr localScopes constructor) (normTypeExpr localScopes argument)
  | .object scope name => .object (normScope localScopes scope) name
  | .modified required scope name element =>
    .modified required (normScope localScopes scope) name (normTypeExpr localScopes element)

/-- Normalize local scopes inside a `FieldRef`. -/
private def normFieldRef (localScopes : List String) (field : FieldRef) : FieldRef :=
  { field with
    owner := normTypeExpr localScopes field.owner
    type := normTypeExpr localScopes field.type }

/-- Normalize a `MethodRef`; when `linkedLocal` holds, callee owner and name are blanked because
    the method's link table already identifies the callee by program index. -/
private def normMethodRef (localScopes : List String) (linkedLocal : Bool)
    (method : MethodRef) : MethodRef :=
  { owner := if linkedLocal then .void else normTypeExpr localScopes method.owner
    name := if linkedLocal then ⟨0⟩ else method.name
    hasThis := method.hasThis
    genericArity := method.genericArity
    returnType := normTypeExpr localScopes method.returnType
    parameters := method.parameters.map (normTypeExpr localScopes)
    methodArguments := method.methodArguments.map (normTypeExpr localScopes) }

/-- Normalize local scopes inside an `OpenSignature`. -/
private def normOpenSignature (localScopes : List String) (sig : OpenSignature) : OpenSignature :=
  { sig with
    returnType := normTypeExpr localScopes sig.returnType
    parameters := sig.parameters.map (normTypeExpr localScopes) }

/-- Normalize local scopes inside a `ManagedSignature`. -/
private def normManagedSignature (localScopes : List String)
    (sig : ManagedSignature) : ManagedSignature :=
  { result := normTypeExpr localScopes sig.result
    parameters := sig.parameters.map (normTypeExpr localScopes) }

/-- Normalize a `ManagedIdentity`, blanking owner and token when its target is a local program
    method checked by index. -/
private def normManagedIdentity (localScopes : List String) (linkedLocal : Bool)
    (id : ManagedIdentity) : ManagedIdentity :=
  { owner := if linkedLocal then "" else normScopedText localScopes id.owner
    token := if linkedLocal then 0 else id.token
    arguments := id.arguments.map (normTypeExpr localScopes) }

/-- Normalize a `LocalKind` (only callable roots carry `ManagedSignature` type expressions). -/
private def normLocalKind (localScopes : List String) : LocalKind → LocalKind
  | .methodPointer sig => .methodPointer (normManagedSignature localScopes sig)
  | .methodTable sig => .methodTable (normManagedSignature localScopes sig)
  | other => other

/-- Normalize a `StaticDescriptor` using program-wide static ordinals and local scopes. -/
private def normStaticDescriptor (localScopes : List String) (staticIds : List Nat)
    (desc : StaticDescriptor) : StaticDescriptor :=
  { desc with
    identity := normalizeStaticId staticIds desc.identity
    field := normFieldRef localScopes desc.field }

/-- Normalize a `HandlerKind` (typed catch clauses carry a `TypeExpr`). -/
private def normHandlerKind (localScopes : List String) : HandlerKind → HandlerKind
  | .catch type => .catch (normTypeExpr localScopes type)
  | .finally => .finally

/-- Normalize an `ExceptionClause`. -/
private def normHandler (localScopes : List String) (clause : ExceptionClause) : ExceptionClause :=
  { clause with kind := normHandlerKind localScopes clause.kind }

/-- Normalize a `Link`, keeping every program index exact while normalizing local scopes and local
    callee tokens inside indirect catalogs. -/
private def normLink (localScopes : List String) (programLength : Nat) : Link → Link
  | .direct method => .direct method
  | .virtual targets =>
    .virtual (targets.map fun (type, target) => (normTypeExpr localScopes type, target))
  | .aggregate constructor size => .aggregate constructor size
  | .holder constructor size field => .holder constructor size field
  | .object constructor bases size fields =>
    .object constructor (bases.map (normTypeExpr localScopes)) size fields
  | .address method => .address method
  | .indirect catalog =>
    .indirect (catalog.map fun entry =>
      { entry with
        identity := normManagedIdentity localScopes (entry.method < programLength) entry.identity })

/-- Whether the link at `pc` resolves exclusively to methods within `[0, programLength)`. -/
private def isLocalLink (programLength : Nat) (method : Method) (pc : Nat) : Bool :=
  match method.linkAt pc with
  | some (.address target) => target < programLength
  | some link =>
    let targets := link.callees
    !targets.isEmpty && targets.all (· < programLength)
  | none => false

/-- Normalize a `LayoutEnvironment` to the metadata read by execution semantics: keep `layouts`
    (all computed offsets, sizes, alignments and aggregate flags) exact, and in `rawLayouts` keep
    normalized identity, `byRefLike`, field types (without explicit-offset declarations), and
    runtime `ValueTuple` packing sign, ignoring layout kind (`explicit`/`auto`), `declaredSize`,
    `interfaces`, `generic`, `declaration` and `genericArguments`. -/
def normLayoutEnvironment (localScopes : List String)
    (env : LayoutEnvironment) : LayoutEnvironment :=
  let rawLayouts := env.rawLayouts.zipIdx.map fun (raw, idx) =>
    let packing :=
      if raw.identity.startsWith (runtimeScope ++ "::") then
        if raw.packing <= 0 then 0 else 1
      else 0
    { identity := normLayoutIdentity localScopes idx raw.identity
      explicit := false
      packing := packing
      declaredSize := 0
      fields := raw.fields.map fun f => { f with offset := none }
      auto := false
      byRefLike := raw.byRefLike
      interfaces := []
      generic := none
      declaration := []
      genericArguments := none }
  { rawLayouts := rawLayouts, layouts := env.layouts }

/-- Normalize a single decoded `Instruction` at `pc`. -/
private def normInstruction (localScopes : List String) (programLength : Nat)
    (method : Method) (pc : Nat) (instr : Instruction) : Instruction :=
  let linkedLocal := isLocalLink programLength method pc
  match instr with
  | .newarr t => .newarr (normTypeExpr localScopes t)
  | .ldobj t => .ldobj (normTypeExpr localScopes t)
  | .stobj t => .stobj (normTypeExpr localScopes t)
  | .initobj t => .initobj (normTypeExpr localScopes t)
  | .sizeof t => .sizeof (normTypeExpr localScopes t)
  | .cpobj t => .cpobj (normTypeExpr localScopes t)
  | .ldelem_any t => .ldelem_any (normTypeExpr localScopes t)
  | .stelem_any t => .stelem_any (normTypeExpr localScopes t)
  | .ldelema t ro => .ldelema (normTypeExpr localScopes t) ro
  | .ldftn id sig =>
    .ldftn (normManagedIdentity localScopes linkedLocal id) (normManagedSignature localScopes sig)
  | .calli sig tail => .calli (normManagedSignature localScopes sig) tail
  | .call callee prefixes =>
    .call (normMethodRef localScopes linkedLocal callee)
      { prefixes with constrained := prefixes.constrained.map (normTypeExpr localScopes) }
  | .callvirt callee => .callvirt (normMethodRef localScopes linkedLocal callee)
  | .newobj ctor => .newobj (normMethodRef localScopes linkedLocal ctor)
  | .castclass t => .castclass (normTypeExpr localScopes t)
  | .isinst t => .isinst (normTypeExpr localScopes t)
  | .ldfld f => .ldfld (normFieldRef localScopes f)
  | .ldflda f => .ldflda (normFieldRef localScopes f)
  | .stfld f => .stfld (normFieldRef localScopes f)
  | .ldsfld f => .ldsfld (normFieldRef localScopes f)
  | .ldsflda f => .ldsflda (normFieldRef localScopes f)
  | .stsfld f => .stsfld (normFieldRef localScopes f)
  | .ldtoken (.type t) => .ldtoken (.type (normTypeExpr localScopes t))
  | .ldtoken (.field f) => .ldtoken (.field (normFieldRef localScopes f))
  | other => other

/-- Normalize a decoded `CIL.Method` for semantic gate comparison. -/
def normMethod (localScopes : List String) (staticIds : List Nat) (programLength : Nat)
    (method : Method) : Method :=
  { profile := method.profile
    code := method.code.zipIdx.map fun (instr, pc) =>
      normInstruction localScopes programLength method pc instr
    locals := method.locals
    localKinds := method.localKinds.map (normLocalKind localScopes)
    staticSites := method.staticSites.map fun (pc, desc) =>
      (pc, normStaticDescriptor localScopes staticIds desc)
    opaqueVectorLocals := method.opaqueVectorLocals
    parameterHomes := method.parameterHomes.map fun (idx, kind) =>
      (idx, normLocalKind localScopes kind)
    declared :=
      { method.declared with
        parameters := method.declared.parameters.map (normTypeExpr localScopes)
        returnType := normTypeExpr localScopes method.declared.returnType }
    environment := normLayoutEnvironment localScopes method.environment
    links := method.links.map fun (pc, link) => (pc, normLink localScopes programLength link)
    returnsValue := method.returnsValue
    handlers := method.handlers.map (normHandler localScopes) }

/-- Normalize a `CallSite` in a raw instruction. Targets linked to a method within the compared
    program (or managed targets at dead sites decoded to `unadmitted`) drop metadata token and
    local name/owner; external targets keep their identity with local scopes normalized. -/
private def normCallSite (localScopes : List String) (programLength : Nat)
    (method : Method) (pc : Nat) (site : CallSite) : CallSite :=
  let dead := match method.code[pc]? with
    | some (.unadmitted _) => true
    | _ => false
  let linkedLocal := isLocalLink programLength method pc
  let localTarget := linkedLocal || (dead && match site.target with
    | .managed _ => true
    | .external _ => false)
  let target := if localTarget then .managed 0
    else match site.target with
      | .managed token => .managed token
      | .external id => .external (normScopedText localScopes id)
  { method := normMethodRef localScopes localTarget site.method
    declared := normOpenSignature localScopes site.declared
    name := if localTarget then "" else normScopedText localScopes site.name
    target := target
    typeArguments := site.typeArguments.map (normTypeExpr localScopes)
    parameterCount := site.parameterCount
    returnsValue := site.returnsValue
    ownerArgumentCount := site.ownerArgumentCount
    staticVirtualInterfaceSlot := site.staticVirtualInterfaceSlot }

/-- Normalize a `RawOperand` at instruction index `pc`. -/
private def normRawOperand (localScopes : List String) (programLength : Nat)
    (method : Method) (pc : Nat) : RawOperand → RawOperand
  | .type t => .type (normTypeExpr localScopes t)
  | .field owner index type name isStatic =>
    .field (normTypeExpr localScopes owner) index (normTypeExpr localScopes type) name isStatic
  | .call site => .call (normCallSite localScopes programLength method pc site)
  | .indirectCall ret params hasThis explicitThis cc =>
    .indirectCall (normTypeExpr localScopes ret) (params.map (normTypeExpr localScopes))
      hasThis explicitThis cc
  | other => other

/-- Normalize a `GenericConstraint` by normalizing local scopes in its constraint identities. -/
private def normGenericConstraint (localScopes : List String)
    (c : GenericConstraint) : GenericConstraint :=
  { flags := c.flags
    types := c.types.map (normScopedText localScopes)
    interfaces := c.interfaces.map (normTypeExpr localScopes) }

/-- Normalize a `RawMethod` for semantic gate comparison, blanking own token/owner/attributes/
    implementation flags and normalizing local scopes, static ordinals and local callee tokens. -/
def normRawMethod (localScopes : List String) (staticIds : List Nat) (programLength : Nat)
    (method : Method) (raw : RawMethod) : RawMethod :=
  { token := 0
    owner := ""
    hasThis := raw.hasThis
    explicitThis := raw.explicitThis
    callingConvention := raw.callingConvention
    attributes := 0
    implementation := 0
    returnType := normTypeExpr localScopes raw.returnType
    parameters := raw.parameters.map (normTypeExpr localScopes)
    locals := raw.locals.map (normTypeExpr localScopes)
    initLocals := raw.initLocals
    maxStack := raw.maxStack
    genericParameters := raw.genericParameters.map (normGenericConstraint localScopes)
    code := raw.code.zipIdx.map fun (instr, pc) =>
      { instr with operand := normRawOperand localScopes programLength method pc instr.operand }
    ownerParameters := raw.ownerParameters.map (normGenericConstraint localScopes)
    ownerArgumentCount := raw.ownerArgumentCount
    receiverClass := raw.receiverClass.map fun _ => .void
    objectFieldCount := raw.objectFieldCount
    objectBases := raw.objectBases.map (normTypeExpr localScopes)
    objectStructFields := raw.objectStructFields.map fun (index, type, size) =>
      (index, normTypeExpr localScopes type, size)
    staticFields := raw.staticFields.map fun (pc, site) =>
      (pc, { site with descriptor := normStaticDescriptor localScopes staticIds site.descriptor })
    handlers := raw.handlers.map (normHandler localScopes) }

/-- One side of a gate comparison: decoded methods in program order, paired with their original
    and closed raw bodies (or `none` for appended CoreLib image rows). -/
structure GateProgram where
  methods : List Method
  originals : List (Option RawMethod)
  closeds : List (Option RawMethod)

/-- Compare two extracted programs for semantic equivalence in `leancil gates`. Appended image
    rows compare their raw definitions directly; local methods compare normalized original/closed
    raw bodies and normalized decoded methods. -/
def gateProgramEqual (left right : GateProgram) : Bool :=
  if left.methods.length != right.methods.length ||
      left.originals.length != left.methods.length ||
      left.closeds.length != left.methods.length ||
      right.originals.length != right.methods.length ||
      right.closeds.length != right.methods.length then
    false
  else
    let count := left.methods.length
    let leftScopes := localScopesOf left.originals
    let rightScopes := localScopesOf right.originals
    let leftStaticIds := staticIdsOf left.methods
    let rightStaticIds := staticIdsOf right.methods
    let check (idx : Nat) : Bool :=
      match left.methods[idx]?, right.methods[idx]?,
          left.originals[idx]?, right.originals[idx]?,
          left.closeds[idx]?, right.closeds[idx]? with
      | some lm, some rm, some lo, some ro, some lc, some rc =>
        let rawOk :=
          match lo, ro, lc, rc with
          | some lOrig, some rOrig, some lClosed, some rClosed =>
            normRawMethod leftScopes leftStaticIds count lm lOrig ==
              normRawMethod rightScopes rightStaticIds count rm rOrig &&
            normRawMethod leftScopes leftStaticIds count lm lClosed ==
              normRawMethod rightScopes rightStaticIds count rm rClosed
          | none, none, none, none => true
          | _, _, _, _ => false
        rawOk &&
          decide (normMethod leftScopes leftStaticIds count lm =
            normMethod rightScopes rightStaticIds count rm)
      | _, _, _, _, _, _ => false
    (List.range count).all check

end CIL.Extraction.GateComparison
