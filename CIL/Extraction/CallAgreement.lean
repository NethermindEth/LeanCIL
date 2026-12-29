import CIL.Extraction.OpaqueLocals
import CIL.Extraction.UnsafeCalls
import CIL.Extraction.Scalars
import CIL.Extraction.LinkIndex
import CIL.Extraction.StaticValues
import CIL.EntryIndex
import CIL.Extraction.CallAdmission

/-!
# Call-site agreement

The method decoder and the literal-method validator interpret the same raw claim. A link leaves
its instruction to the managed-call checks. An unlinked site either names its exact instruction
or requires a hole, which cannot be live in a validated method.
-/

namespace CIL.Extraction

deriving instance DecidableEq for Instruction

/-- The required emission at a method-token site. A linked operation is checked with its target. -/
inductive CallRequirement where
  | linked
  | instruction (operation : Instruction)
  | hole (opcode : Nat)

/-- An occupied site preserves a resolving entry's declaration and profile requirements. -/
def ModelCatalog.linkedRequirement (catalog : ModelCatalog) (environment : CallLayouts)
    (profile : FeatureProfile) (raw : RawInstruction) : CallRequirement :=
  match raw.operand, callOpcode? raw.opcode with
  | .call site, some opcode =>
    if (catalog.table.entry? opcode site.method).any (fun entry =>
        match entry.select? site.method with
        | none => entry.ownsName
        | some overload =>
          match overload.resolve environment site.method with
          | some model => !overload.operand.bindsSite site || !model.available profile
          | none => entry.ownsName) then
      .hole raw.opcode
    else .linked
  | _, _ => .linked

/-- Registered runtime calls retain their checked operand and profile rules. -/
def ModelCatalog.runtimeRequirement (catalog : ModelCatalog) (environment : CallLayouts)
    (profile : FeatureProfile) (raw : RawInstruction) : CallRequirement :=
  let missing := CallRequirement.hole raw.opcode
  match raw.operand, callOpcode? raw.opcode with
  | .call site, some opcode =>
    let overload := (catalog.table.entry? opcode site.method).bind (·.select? site.method)
    if overload.any (fun selected => selected.operand.bindsSite site &&
        (selected.resolve environment site.method).any (·.available profile)) then
      match opcode with
      | .call => .instruction (.call site.method {})
      | .callvirt => .instruction (.callvirt site.method)
      | .newobj => .instruction (.newobj site.method)
    else missing
  | _, _ => missing

/-- An explicit effect preserves the complete closed declaration and raw call operand. -/
def ModelCatalog.externalSite (catalog : ModelCatalog) (externalCalls : List EffectBinding)
    (raw : RawInstruction) : Bool :=
  match raw.operand with
  | .call site =>
    CIL.Extraction.externalSite externalCalls raw &&
      (callOpcode? raw.opcode).any (fun opcode => (catalog.table.entry? opcode site.method).isNone)
  | _ => false

/-- Decode the raw claim using the layouts, profile and explicitly declared external effects. -/
def ModelCatalog.callRequirement (catalog : ModelCatalog) (environment : CallLayouts)
    (profile : FeatureProfile) (link : Option Link) (raw : RawInstruction)
    (externalCalls : List EffectBinding := []) : CallRequirement :=
  let missing := CallRequirement.hole raw.opcode
  let layouts := environment.toLayoutEnvironment
  match siteClaim layouts link raw catalog.table.claims externalCalls with
  | .link => catalog.linkedRequirement environment profile raw
  | .refused => missing
  | .model => catalog.runtimeRequirement environment profile raw
  | .external =>
    if catalog.externalSite externalCalls raw then
      match raw.operand with
      | .call site =>
        match callOpcode? raw.opcode with
        | some .call => .instruction (.call site.method {})
        | some .callvirt => .instruction (.callvirt site.method)
        | _ => missing
      | _ => missing
    else missing

/-- The raw decoder supplies an instruction only where a link claims the site. -/
def CallRequirement.decode (otherwise : Unit → Instruction) : CallRequirement → Instruction
  | .linked => otherwise ()
  | .instruction operation => operation
  | .hole opcode => .unadmitted opcode

/-- A missing instruction has a single representation and cannot occur at a live pc. -/
def CallRequirement.accepts (live : Bool) (emitted : Instruction) : CallRequirement → Bool
  | .linked => true
  | .instruction operation => decide (emitted = operation)
  | .hole opcode => !live && decide (emitted = .unadmitted opcode)

/-- A method-token site satisfies its raw claim. At other opcodes no call obligation applies. -/
def ModelCatalog.agreesAt (catalog : ModelCatalog) (environment : CallLayouts)
    (profile : FeatureProfile) (raw : RawInstruction) (emitted : Instruction)
    (link : Option Link) (live : Bool) (externalCalls : List EffectBinding := []) : Bool :=
  if methodTokenCall raw.opcode then
    (catalog.callRequirement environment profile link raw externalCalls).accepts live emitted
  else true

/-- Check one emitted instruction against its method's layouts and raw claim. -/
def ModelCatalog.siteAgrees (catalog : ModelCatalog) (environment : LayoutEnvironment)
    (profile : FeatureProfile) (raw : RawInstruction) (emitted : Instruction)
    (link : Option Link := none) (live : Bool := false)
    (externalCalls : List EffectBinding := []) : Bool :=
  catalog.agreesAt environment.callLayouts profile raw emitted link live externalCalls

/-- A folded site emits its role, a live call satisfies its claim, and a dead call is a hole. -/
def ModelCatalog.emissionAgrees (catalog : ModelCatalog) (layouts : CallLayouts)
    (profile : FeatureProfile) (raw : RawInstruction) (emitted : Instruction)
    (link : Option Link) (role : Option FoldRole) (live : Bool)
    (externalCalls : List EffectBinding := []) : Bool :=
  if live then
    if foldOwnsSite role then decide (role.bind (Instruction.ofRole? · none raw) = some emitted)
    else catalog.agreesAt layouts profile raw emitted link true externalCalls
  else !methodTokenCall raw.opcode || decide (emitted = .unadmitted raw.opcode)

/-- The instruction walk checks live claims and the representation of dead calls. -/
private def modelSitesAgree (catalog : ModelCatalog) (environment : LayoutEnvironment)
    (profile : FeatureProfile) (closed : RawMethod) (reachable : List Bool)
    (code : List Instruction) (links : Array (Option Link)) (externalCalls : List EffectBinding) :
    Bool :=
  let layouts := environment.callLayouts
  let roles := (foldRoles closed.code).toArray
  all3 (fun (raw, pc) live emitted =>
    catalog.emissionAgrees layouts profile raw emitted
      (indexedRead? links pc).join (indexedRead? roles pc).join live externalCalls)
    closed.code.zipIdx reachable code

/-- Every live call fits its claim. Links and raw fold roles are indexed once per body. -/
def ModelsAgree (catalog : ModelCatalog) (environment : LayoutEnvironment)
    (profile : FeatureProfile) (closed : RawMethod) (reachable : List Bool)
    (code : List Instruction) (links : Array (Option Link) := #[])
    (externalCalls : List EffectBinding := []) : Prop :=
  closed.code.length = reachable.length ∧ closed.code.length = code.length ∧
    modelSitesAgree catalog environment profile closed reachable code links externalCalls = true

instance (catalog : ModelCatalog) (environment : LayoutEnvironment) (profile : FeatureProfile)
    (closed : RawMethod) (reachable : List Bool) (code : List Instruction)
    (links : Array (Option Link)) (externalCalls : List EffectBinding) :
    Decidable (ModelsAgree catalog environment profile closed reachable code links
      externalCalls) :=
  decidable_of_iff (modelSitesAgree catalog environment profile closed reachable code links
    externalCalls =
    true) <| by
    constructor
    · intro checked
      unfold modelSitesAgree at checked
      have sizes := all3_lengths checked
      exact ⟨by simpa using sizes.1, by simpa using sizes.2, checked⟩
    · exact fun agreed => agreed.2.2

/-- Every live call fits a managed link, builtin model or explicit external declaration.
    Agreement checks admission, never the implementation of an external effect. -/
def RuntimeModelsAgree (closed : RawMethod) (reachable : List Bool) (method : Method) : Prop :=
  ModelsAgree runtimeCatalog method.environment method.profile closed reachable method.code
    (if reachable.contains true then
      (linkReads method.links (List.range method.code.length)).toArray else #[])
    method.externalCalls

instance (closed : RawMethod) (reachable : List Bool) (method : Method) :
    Decidable (RuntimeModelsAgree closed reachable method) :=
  inferInstanceAs (Decidable (ModelsAgree _ _ _ _ _ _ _ _))

/-- A live method-token site outside a fold has a claim. -/
def SiteClaimTotal (environment : LayoutEnvironment) (link : Option Link) (raw : RawInstruction)
    (live : Bool) (role : Option FoldRole := none)
    (externalCalls : List EffectBinding := []) : Prop :=
  (live && !foldOwnsSite role) = true → methodTokenCall raw.opcode = true →
    siteClaim environment link raw runtimeModels.claims externalCalls ≠ .refused

/-- Every live method-token site outside a fold in a validated body has a raw claim. -/
theorem RuntimeModelsAgree.siteClaimTotal {closed : RawMethod} {reachable : List Bool}
    {method : Method} (agree : RuntimeModelsAgree closed reachable method)
    {pc : Nat} {raw : RawInstruction} (atRaw : closed.code[pc]? = some raw)
    (atLive : reachable[pc]? = some true) :
    SiteClaimTotal method.environment (method.linkAt pc) raw true
      ((foldRoles closed.code)[pc]?.join) method.externalCalls := by
  intro ordinary token refused
  simp only [Bool.true_and, Bool.not_eq_true'] at ordinary
  have live := List.contains_iff_mem.mpr (List.mem_of_getElem? atLive)
  simp only [RuntimeModelsAgree, live, ite_true] at agree
  obtain ⟨_, lengthCode, checks⟩ := agree
  have inside : pc < closed.code.length := (List.getElem?_eq_some_iff.mp atRaw).1
  have inCode : pc < method.code.length := lengthCode ▸ inside
  have zipped : closed.code.zipIdx[pc]? = some (raw, pc) := by
    simp [List.getElem?_zipIdx, atRaw]
  have checked := all3_at checks zipped atLive (List.getElem?_eq_getElem inCode)
  have linkAt : (linkReads method.links (List.range method.code.length))[pc]?.join =
      method.linkAt pc := by simp [linkReads_eq, inCode, Method.linkAt]
  change siteClaim method.environment (method.linkAt pc) raw
    runtimeCatalog.table.claims method.externalCalls = .refused at refused
  simp [ModelCatalog.emissionAgrees, ordinary, ModelCatalog.agreesAt, token, linkAt,
    ModelCatalog.callRequirement, refused,
    CallRequirement.accepts] at checked

#print axioms RuntimeModelsAgree.siteClaimTotal

/-- At a live pc that a fold owns, a validated body emits exactly the instruction the fold role
    fixes, so a call inside a fold cannot emit anything else. -/
theorem RuntimeModelsAgree.foldOwnedSite {closed : RawMethod} {reachable : List Bool}
    {method : Method} (agree : RuntimeModelsAgree closed reachable method)
    {pc : Nat} {raw : RawInstruction} {emitted : Instruction}
    (atRaw : closed.code[pc]? = some raw) (atLive : reachable[pc]? = some true)
    (atCode : method.code[pc]? = some emitted)
    (owned : foldOwnsSite ((foldRoles closed.code)[pc]?.join) = true) :
    ((foldRoles closed.code)[pc]?.join).bind (Instruction.ofRole? · none raw) =
      some emitted := by
  have live := List.contains_iff_mem.mpr (List.mem_of_getElem? atLive)
  simp only [RuntimeModelsAgree, live, ite_true] at agree
  obtain ⟨_, _, checks⟩ := agree
  have zipped : closed.code.zipIdx[pc]? = some (raw, pc) := by
    simp [List.getElem?_zipIdx, atRaw]
  have checked := all3_at checks zipped atLive atCode
  simp only [ModelCatalog.emissionAgrees, ite_true] at checked
  simpa [owned] using checked

#print axioms RuntimeModelsAgree.foldOwnedSite

/-- A readonly value can have a non-framework owner in another assembly.
    `StaticIdentitiesValid` binds its token to a carried field row.
    Arrays and singleton getters require local owners. -/
private def pinnedStaticOwner (methodOwner : String) (descriptor : StaticDescriptor) : Bool :=
  let scope := String.ofList ((metadataChars methodOwner).takeWhile (· != ':'))
  if scope.isEmpty || !ownedBy scope methodOwner then false else
  let admits := fun (assembly : String) =>
    scope == assembly || descriptor.array.isNone && !descriptor.field.type.objectApplication &&
      !assembly.isEmpty && assembly != runtimeScope && assembly != coreLibraryScope
  match descriptor.field.owner with
  | .object assembly _ | .atom assembly _ _ => admits assembly
  | .primitive _ => scope == runtimeScope
  | .aggregate identity _ => (flatOwnerScope? identity).any admits
  | _ => false

/-- Loads and addresses bind immutable storage; an array field is only loaded. A store does not
    decode, so its position stays a hole and a method with a reachable store is refused. -/
private def ordinaryStaticInstruction (environment : CallLayouts) (methodOwner : String)
    (descriptor : StaticDescriptor) (opcode : Nat) : Option Instruction := do
  let field := descriptor.field
  guard (pinnedStaticOwner methodOwner descriptor && descriptor.alignment == 1)
  guard (staticStorageMatches field.type descriptor)
  if descriptor.array.isSome || field.type.objectApplication then
    guard (opcode == 126 && initializerYields [] descriptor)
  else
    if descriptor.scalar.isNone then
      guard (environment.valueShape field.type == .aggregate descriptor.bytes.length)
    if descriptor.opaqueValue then
      guard (opcode == 126 && initializerYields [] descriptor)
    else
      let init ← descriptor.initializer
      guard (init.literal.isNone || initializerYields [] descriptor)
  guard (opcode == 126 || opcode == 127)
  Instruction.staticField? opcode field

/-- The raw operand names the descriptor's field. An RVA site also requires its full blob. -/
private def staticInstruction (profile : FeatureProfile) (environment : CallLayouts)
    (methodOwner : String) (site : Option StaticFieldSite) (raw : RawInstruction) :
    Option Instruction := do
  if let some word := platformField raw then
    guard (profile.littleEndian && site.isNone)
    return .ldc_i4 word
  if emptyStringLoad raw then
    guard site.isNone
    return .ldstr ""
  let data ← site
  let field := data.descriptor.field
  guard (raw.operand == .field field.owner field.index field.type field.name true)
  let some size := data.rvaSize |
    return ← ordinaryStaticInstruction environment methodOwner data.descriptor raw.opcode
  guard (size > 0 && data.descriptor.bytes.length == size &&
    data.descriptor.alignment ∈ [1, 2, 4, 8] && data.descriptor.initializer.isNone &&
    data.descriptor.scalar.isNone && !data.descriptor.opaqueValue)
  match raw.opcode with
  | 127 => return .ldsflda field
  | 208 => return .ldtoken (.field field)
  | _ => none

/-- A call's raw claim determines its required instruction. Occupied pcs keep the linked
    prefixes for the managed-call checks.
    An unlinked site decodes through the runtime table only where `modelSite` holds. -/
def methodInstruction (profile : FeatureProfile) (environment : CallLayouts)
    (methodOwner : String) (statics : Std.TreeMap Nat StaticFieldSite) (occupied : Std.TreeSet Nat)
    (roles : Array (Option FoldRole)) (reachable : Array Bool)
    (externalCalls : List EffectBinding := []) :
    SiteDecoder :=
  let live := fun pc => (indexedRead? reachable pc).getD false
  Instruction.withSiteDecoder roles live fun pc previous raw =>
    if !methodTokenCall raw.opcode then
      if occupied.contains pc || previous.any (isPrefixOpcode ·.opcode) then .unadmitted raw.opcode
      else (staticInstruction profile environment methodOwner statics[pc]? raw).getD
        (.unadmitted raw.opcode)
    else if occupied.contains pc then
      (runtimeCatalog.linkedRequirement environment profile raw).decode
        (fun _ => Instruction.ofRaw previous raw)
    else if !modelSite previous raw then .unadmitted raw.opcode
    else
      (runtimeCatalog.callRequirement environment profile none raw externalCalls).decode
        (fun _ => Instruction.ofRaw previous raw)

/-- Decode an ordinary body using only the predecessor required by the value decoder. -/
private def plainCode (previous : Option RawInstruction) : List RawInstruction → List Instruction
  | [] => []
  | raw :: rest => Instruction.ofClosedValue previous raw :: plainCode (some raw) rest

/-- Ignoring the unused pc in an ordinary body preserves each decoded instruction. -/
private theorem plainCode_eq (code : List RawInstruction) (previous : Option RawInstruction)
    (pc : Nat) : plainCode previous code =
      Instruction.ofRawCode previous code (fun _ => Instruction.ofClosedValue) pc := by
  induction code generalizing previous pc with
  | nil => rfl
  | cons first rest ih => exact congrArg (List.cons _) (ih (some first) (pc + 1))

#print axioms plainCode_eq

/-- The closed body's instruction list, including call claims at its occupied and unlinked pcs. -/
def methodCode (profile : FeatureProfile) (environment : LayoutEnvironment)
    (links : List (Nat × Link)) (reachable : List Bool) (closed : RawMethod)
    (externalCalls : List EffectBinding := []) : List Instruction :=
  if plainBody closed.code reachable then plainCode none closed.code
  else
    let occupied := Std.TreeSet.ofList (links.map Prod.fst) compare
    let roles := (foldRoles closed.code).toArray
    Instruction.ofRawCode none closed.code (methodInstruction profile environment.callLayouts
      closed.owner (firstEntryIndex closed.staticFields) occupied roles reachable.toArray
      externalCalls)

/-- Both decoding paths implement the same reachability, link and fold rule at every pc. -/
theorem methodCode_eq (profile : FeatureProfile) (environment : LayoutEnvironment)
    (links : List (Nat × Link)) (reachable : List Bool) (closed : RawMethod)
    (externalCalls : List EffectBinding := []) :
    methodCode profile environment links reachable closed externalCalls =
      Instruction.ofRawCode none closed.code (methodInstruction profile environment.callLayouts
        closed.owner (firstEntryIndex closed.staticFields)
        (Std.TreeSet.ofList (links.map Prod.fst) compare)
        (foldRoles closed.code).toArray reachable.toArray externalCalls) := by
  unfold methodCode
  split
  · rename_i plain
    rw [plainCode_eq _ _ 0]
    apply List.ext_getElem?
    intro pc
    simp only [Instruction.ofRawCode_getElem?, Instruction.ofRawAt]
    cases found : closed.code[pc]? with
    | none => rfl
    | some raw =>
      obtain ⟨live, ordinary, role⟩ := plainBody_at (closed := closed) plain found
      simp [methodInstruction, Instruction.withSiteDecoder, live, ordinary, role]
  · rfl

#print axioms methodCode_eq

/-- The occupied-pc index contains precisely the positions with a link. -/
private theorem occupied_eq (links : List (Nat × Link)) (pc : Nat) :
    (Std.TreeSet.ofList (links.map Prod.fst) compare).contains pc =
      (linkLookup links pc).isSome := by
  simp only [Std.TreeSet.contains_ofList, linkLookup]
  induction links with
  | nil => rfl
  | cons entry rest ih =>
    simp only [List.map_cons, List.contains_cons, List.find?_cons]
    by_cases same : entry.1 = pc
    · simp [same]
    · simp only [beq_eq_false_iff_ne.mpr same, beq_eq_false_iff_ne.mpr (Ne.symm same),
        Bool.false_or, ih]

#print axioms occupied_eq

/-- A method-token opcode with a different operand cannot decode as a linked instruction. -/
private theorem malformedCall (previous : Option RawInstruction) (raw : RawInstruction)
    (token : methodTokenCall raw.opcode = true) (missing : (raw.operand matches .call _) = false) :
    Instruction.ofRaw previous raw = .unadmitted raw.opcode := by
  obtain ⟨offset, opcode, operand⟩ := raw
  simp only [methodTokenCall, Bool.or_eq_true, beq_iff_eq] at token
  rcases token with (rfl | rfl) | rfl <;> cases operand <;> try contradiction
  all_goals
    unfold Instruction.ofRaw Instruction.ofRaw?
    split <;> try rfl
  all_goals
    rename_i isStatic _
    cases isStatic <;>
      simp [Instruction.instanceField?, Instruction.staticField?, FieldRef.ofOperand?, Option.bind]
    all_goals repeat' split <;> rfl

#print axioms malformedCall

/-- The runtime agreement check holds at every decoded site except a live refused instruction. -/
theorem RuntimeModelsAgree.of_decoded_site {profile : FeatureProfile}
    {env : LayoutEnvironment} {links : List (Nat × Link)} {reachable : List Bool}
    {externalCalls : List EffectBinding}
    {closed : RawMethod} {pc : Nat} {raw : RawInstruction} {live : Bool} {emitted : Instruction}
    (found : closed.code[pc]? = some raw) (active : reachable[pc]? = some live)
    (decoded : (methodCode profile env links reachable closed externalCalls)[pc]? = some emitted)
    (admitted : live = true → ∀ opcode, emitted ≠ .unadmitted opcode) :
    runtimeCatalog.emissionAgrees env.callLayouts profile raw emitted (linkLookup links pc)
      ((foldRoles closed.code)[pc]?.join) live externalCalls = true := by
  rw [methodCode_eq profile env links reachable closed externalCalls,
    Instruction.ofRawCode_getElem? closed.code pc _, Instruction.ofRawAt,
    found] at decoded
  have same := Option.some.inj decoded
  simp only [methodInstruction, Instruction.withSiteDecoder, indexedRead?_eq,
    List.getElem?_toArray, active, Option.getD_some, occupied_eq] at same
  cases live with
  | false => simp_all [ModelCatalog.emissionAgrees]
  | true =>
    generalize (foldRoles closed.code)[pc]?.join = role at *
    simp only [Bool.not_true, Bool.false_eq_true, ite_false] at same
    simp only [ModelCatalog.emissionAgrees, ite_true]
    cases owned : foldOwnsSite role
    · simp only [Bool.false_eq_true, ite_false, ModelCatalog.agreesAt]
      cases token : methodTokenCall raw.opcode
      · rfl
      · simp only [ite_true]
        simp only [boundSite, token, Bool.true_or, owned, Bool.not_false, Bool.and_true,
          ite_true, Bool.not_true, Bool.false_eq_true, ite_false] at same
        cases link : linkLookup links pc with
        | none =>
          simp only [link, Option.isSome_none, Bool.false_eq_true, ite_false] at same
          split at same
          · exact absurd same.symm (admitted rfl _)
          · cases req : runtimeCatalog.callRequirement env.callLayouts profile none raw
                externalCalls <;>
              simp_all [CallRequirement.decode, CallRequirement.accepts]
            exact admitted _ same.symm
        | some target =>
          simp only [link, Option.isSome_some, ite_true] at same
          cases operand : raw.operand with
          | call site =>
            simp only [ModelCatalog.callRequirement, siteClaim, token, operand, Bool.not_true,
              Bool.false_eq_true, ite_false, Option.isSome_some, ite_true]
            unfold ModelCatalog.linkedRequirement at same ⊢
            rw [operand] at same ⊢
            repeat' split at same
            all_goals simp_all [CallRequirement.accepts, CallRequirement.decode]
            exact admitted _ same.symm
          | _ =>
            have hole := malformedCall (rawBefore (closed.code[·]?) pc) raw token
              (by simp [operand])
            simp [ModelCatalog.linkedRequirement, operand, CallRequirement.decode, hole] at same
            exact absurd same.symm (admitted rfl _)
    · cases role with
      | none => contradiction
      | some part =>
        cases part <;> simp_all [foldOwnsSite, Instruction.ofRole?]
        all_goals by_cases load : raw.opcode = 20 <;> by_cases valid : raw.operand = .none <;>
          simp_all [eq_comm]

#print axioms RuntimeModelsAgree.of_decoded_site

/-- No static instruction decodes to `.pop`. -/
private theorem staticInstruction_ne_pop {profile : FeatureProfile} {environment : CallLayouts}
    {methodOwner : String} {site : Option StaticFieldSite} {raw : RawInstruction}
    (decoded : staticInstruction profile environment methodOwner site raw = some .pop) :
    False := by
  unfold staticInstruction ordinaryStaticInstruction at decoded
  simp only [Bind.bind, Option.bind, Pure.pure, guard] at decoded
  repeat' first
    | cases decoded
    | (split at decoded <;> try dsimp only at decoded)
    | unfold Instruction.staticField? at decoded

/-- `linkedRequirement` never emits `.pop`. -/
private theorem linkedRequirement_ne_pop (catalog : ModelCatalog) (environment : CallLayouts)
    (profile : FeatureProfile) (raw : RawInstruction) :
    catalog.linkedRequirement environment profile raw ≠ .instruction .pop := by
  intro eq
  unfold ModelCatalog.linkedRequirement at eq
  repeat' first | cases eq | split at eq

/-- `callRequirement` never emits `.pop`. -/
private theorem runtimeRequirement_ne_pop (catalog : ModelCatalog) (environment : CallLayouts)
    (profile : FeatureProfile) (raw : RawInstruction) :
    catalog.runtimeRequirement environment profile raw ≠ .instruction .pop := by
  intro eq
  cases operand : raw.operand with
  | call site =>
    cases selected : callOpcode? raw.opcode with
    | none => simp [ModelCatalog.runtimeRequirement, operand, selected] at eq
    | some operation =>
      simp only [ModelCatalog.runtimeRequirement, operand, selected] at eq
      clear selected
      split at eq <;> cases operation <;> cases eq
  | _ => simp [ModelCatalog.runtimeRequirement, operand] at eq

/-- Neither a registered call nor an explicit external effect erases a call as a pop. -/
private theorem callRequirement_ne_pop (catalog : ModelCatalog) (environment : CallLayouts)
    (profile : FeatureProfile) (link : Option Link) (raw : RawInstruction)
    (externalCalls : List EffectBinding) :
    catalog.callRequirement environment profile link raw externalCalls ≠ .instruction .pop := by
  intro eq
  unfold ModelCatalog.callRequirement at eq
  dsimp only at eq
  split at eq
  · exact linkedRequirement_ne_pop catalog environment profile raw eq
  · cases eq
  · exact runtimeRequirement_ne_pop catalog environment profile raw eq
  · split at eq
    · cases operand : raw.operand <;> simp only [operand] at eq
      all_goals first | cases eq | (split at eq <;> cases eq)
    · cases eq

/-- `methodInstruction` never replaces a call-family opcode with `.pop`. -/
theorem methodInstruction_callEmitsNoPop (profile : FeatureProfile) (environment : CallLayouts)
    (methodOwner : String) (statics : Std.TreeMap Nat StaticFieldSite)
    (occupied : Std.TreeSet Nat) (roles : Array (Option FoldRole)) (reachable : Array Bool)
    (pc : Nat) (previous : Option RawInstruction) (raw : RawInstruction)
    (externalCalls : List EffectBinding := []) :
    callEmitsNoPop raw (methodInstruction profile environment methodOwner statics occupied
      roles reachable externalCalls pc previous raw) = true := by
  suffices h : callFamilyOpcodes.contains raw.opcode = true →
      methodInstruction profile environment methodOwner statics occupied
        roles reachable externalCalls pc previous raw ≠ .pop by
    unfold callEmitsNoPop
    cases eq : methodInstruction profile environment methodOwner statics occupied
        roles reachable externalCalls pc previous raw with
    | pop =>
      cases isCall : callFamilyOpcodes.contains raw.opcode
      · rfl
      · exact (h isCall eq).elim
    | _ => rfl
  intro isCall isPop
  have callOp : raw.opcode = 40 ∨ raw.opcode = 41 ∨ raw.opcode = 111 ∨ raw.opcode = 115 := by
    simp only [callFamilyOpcodes, List.contains_cons, List.contains_nil, Bool.or_false,
      Bool.or_eq_true, beq_iff_eq] at isCall
    rcases isCall with h | h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h))
  unfold methodInstruction Instruction.withSiteDecoder at isPop
  dsimp only at isPop
  have ofRaw_pop : ∀ prev, Instruction.ofRaw prev raw ≠ .pop := by
    intro prev h
    unfold Instruction.ofRaw at h
    cases dec : Instruction.ofRaw? prev raw with
    | none => simp [dec] at h
    | some op => simp [dec] at h; subst h; exact Instruction.ofRaw?_ne_pop_of_call callOp dec
  have ofClosed_pop : ∀ prev, Instruction.ofClosedValue prev raw ≠ .pop := by
    intro prev h
    unfold Instruction.ofClosedValue at h
    repeat' first | exact ofRaw_pop prev h | cases h | split at h
  split at isPop
  · cases isPop
  · split at isPop
    · split at isPop
      · split at isPop
        · cases isPop
        · cases s : staticInstruction profile environment methodOwner statics[pc]? raw with
          | none => simp [s] at isPop
          | some op =>
            simp [s] at isPop; subst isPop
            exact staticInstruction_ne_pop s
      · split at isPop
        · cases req : runtimeCatalog.linkedRequirement environment profile raw with
          | linked => simp [req, CallRequirement.decode] at isPop; exact ofRaw_pop _ isPop
          | instruction op =>
            simp [req, CallRequirement.decode] at isPop; subst isPop
            exact linkedRequirement_ne_pop _ _ _ _ req
          | hole _ => simp [req, CallRequirement.decode] at isPop
        · split at isPop
          · cases isPop
          · cases req : runtimeCatalog.callRequirement environment profile none raw
                externalCalls with
            | linked => simp [req, CallRequirement.decode] at isPop; exact ofRaw_pop _ isPop
            | instruction op =>
              simp [req, CallRequirement.decode] at isPop; subst isPop
              exact callRequirement_ne_pop _ _ _ _ _ _ req
            | hole _ => simp [req, CallRequirement.decode] at isPop
    · split at isPop
      · exact ofClosed_pop _ isPop
      · split at isPop
        · cases isPop
        · exact ofClosed_pop _ isPop
      · rename_i role _ _
        cases r : Instruction.ofRole? role previous raw with
        | none => simp [r] at isPop
        | some op =>
          simp [r] at isPop; subst isPop
          exact Instruction.ofRole?_ne_pop_of_call callOp r

#print axioms methodInstruction_callEmitsNoPop

end CIL.Extraction
