import Lean
import Lean.Replay

/-! Shared kernel replay of an exact target set, used by certification and the native auditor. -/

namespace CIL.Replay

/-- The compiled file of `module` on the search path: the first entry that holds it.
Lean's own lookup reads a module only under the first entry holding its root, so where several
entries share a root, such as a consumer's own namespace beside a staged contract interface,
it misses every module of the later entries. -/
def findModuleOLean (module : Lean.Name) : IO System.FilePath := do
  let found ← Lean.findOLean module
  if (← found.pathExists) then return found
  for entry in ← Lean.searchPathRef.get do
    let path := Lean.modToFilePath entry module "olean"
    if (← path.pathExists) then return path
  return found

/-- The parts of the compiled module at `olean` that `readReplayParts` and Lean's importer read. -/
def moduleArtifacts (olean : System.FilePath) : IO Lean.ImportArtifacts := do
  let mut data := #[olean]
  let serverPath := Lean.OLeanLevel.server.adjustFileName olean
  if (← serverPath.pathExists) then
    data := data.push serverPath
    let privatePath := Lean.OLeanLevel.private.adjustFileName olean
    if (← privatePath.pathExists) then data := data.push privatePath
  let signature := olean.withExtension "ir.sig"
  let ir := if (← signature.pathExists) then #[signature, olean.withExtension "ir"] else #[]
  return .ofArrays #[data, ir]

/-- Every compiled module below `directory`, the directory of `module`'s components. -/
private partial def compiledModules (directory : System.FilePath) (module : Lean.Name) :
    IO (Array (Lean.Name × System.FilePath)) := do
  let mut found : Array (Lean.Name × System.FilePath) := #[]
  for item in ← directory.readDir do
    if (← item.path.isDir) then
      found := found ++ (← compiledModules item.path (module.str item.fileName))
    else if item.path.extension == some "olean" then
      if let some stem := item.path.fileStem then found := found.push (module.str stem, item.path)
  return found

/-- The directories on the search path in search order, each once and under its first spelling.
A directory listed again holds no module that its first entry lacks. -/
def searchDirectories : IO (Array System.FilePath) := do
  let mut directories : Array System.FilePath := #[]
  let mut locations : Std.HashSet String := {}
  for entry in ← Lean.searchPathRef.get do
    unless (← entry.isDir) do continue
    let location := (← IO.FS.realPath entry).toString
    if locations.contains location then continue
    locations := locations.insert location
    directories := directories.push entry
  return directories

/-- Artifacts of the modules that only `findModuleOLean`, not Lean's own lookup, finds, for the
importer to read in its place. Only roots that several search directories hold are scanned. -/
def sharedRootArtifacts : IO (Lean.NameMap Lean.ImportArtifacts) := do
  let entries ← searchDirectories
  let mut holders : Std.HashMap String Nat := {}
  for entry in entries do
    let mut roots : Std.HashSet String := {}
    for item in ← entry.readDir do
      if (← item.path.isDir) then roots := roots.insert item.fileName
      else if item.path.extension == some "olean" then
        if let some stem := item.path.fileStem then roots := roots.insert stem
    for root in roots do holders := holders.insert root (holders.getD root 0 + 1)
  let mut arts : Lean.NameMap Lean.ImportArtifacts := {}
  for entry in entries do
    for (root, count) in holders do
      if count < 2 then continue
      let mut modules : Array (Lean.Name × System.FilePath) := #[]
      let rootFile := Lean.modToFilePath entry (.mkSimple root) "olean"
      if (← rootFile.pathExists) then modules := modules.push (.mkSimple root, rootFile)
      let directory := entry / root
      if (← directory.isDir) then
        modules := modules ++ (← compiledModules directory (.mkSimple root))
      for (module, path) in modules do
        if arts.contains module || (← (← Lean.findOLean module).pathExists) then continue
        arts := arts.insert module (← moduleArtifacts path)
  return arts

/-- Reads exported imports and complete declarations from every available module part. -/
unsafe def readReplayParts (module : Lean.Name) : IO (Lean.ModuleData × Lean.ModuleData) := do
  let modulePath ← findModuleOLean module
  unless (← modulePath.pathExists) do
    throw <| IO.userError s!"object file '{modulePath}' of module {module} does not exist"
  let mut paths := #[modulePath]
  let serverPath := Lean.OLeanLevel.server.adjustFileName modulePath
  if (← serverPath.pathExists) then
    paths := paths.push serverPath
    let privatePath := Lean.OLeanLevel.private.adjustFileName modulePath
    if (← privatePath.pathExists) then paths := paths.push privatePath
  let parts ← Lean.readModuleDataParts paths
  if h : parts.size = 0 then throw <| IO.userError "failed to read module data" else
  return (parts[0].1, parts[parts.size - 1].1)

/-- Identical on-demand theorem declarations obey the toolchain replay duplicate rule. -/
def sameReplayTheorem : Lean.ConstantInfo → Lean.ConstantInfo → Bool
  | .thmInfo first, .thmInfo second => first.name == second.name && first.type == second.type &&
      first.levelParams == second.levelParams && first.all == second.all
  | _, _ => false

/-! Kernel replay with concurrent declaration checks, adapted from `Lean.Kernel.Environment.replay`.
Each definition, theorem, opaque and axiom is added unchecked in dependency order and then
checked against the environment that preceded it, which is exactly what sequential replay checks.
Inductives, the quotient and postponed constructor/recursor comparisons stay sequential. -/

/-- Checking-boundary failures that can identify a rejected owned declaration. -/
inductive RejectionKind where
  | unknownConstant | alreadyDeclared | declTypeMismatch | declHasMVars | declHasFVars
  | funExpected | typeExpected | letTypeMismatch | exprTypeMismatch | appTypeMismatch
  | invalidProj | thmTypeIsNotProp | constructorMismatch | recursorMismatch
  deriving BEq, Repr

/-- Classifies kernel failures without interpreting diagnostic text. -/
def rejectionKind : Lean.Kernel.Exception → Option RejectionKind
  | .unknownConstant .. => some .unknownConstant
  | .alreadyDeclared .. => some .alreadyDeclared
  | .declTypeMismatch .. => some .declTypeMismatch
  | .declHasMVars .. => some .declHasMVars
  | .declHasFVars .. => some .declHasFVars
  | .funExpected .. => some .funExpected
  | .typeExpected .. => some .typeExpected
  | .letTypeMismatch .. => some .letTypeMismatch
  | .exprTypeMismatch .. => some .exprTypeMismatch
  | .appTypeMismatch .. => some .appTypeMismatch
  | .invalidProj .. => some .invalidProj
  | .thmTypeIsNotProp .. => some .thmTypeIsNotProp
  | .other .. | .deterministicTimeout | .excessiveMemory | .deepRecursion | .interrupted => none

/-- A declaration rejected at a kernel checking boundary. -/
structure ReplayRejection where
  declaration : Lean.Name
  kind : RejectionKind

/-- Diagnostic replay never establishes verification success. -/
inductive ReplayDiagnostic where
  | accepted
  | rejected (rejection : ReplayRejection)
  | unavailable (message : String)

/-- Kernel verdict for one deferred declaration check. -/
inductive CheckOutcome where
  | accepted
  | cancelled
  | rejected (message : String) (kind : Option RejectionKind)

/-- Constants being replayed and the deferred checks issued so far. -/
structure ReplayContext where
  newConstants : Std.HashMap Lean.Name Lean.ConstantInfo
  cancel : IO.CancelToken
  checks : IO.Ref (Array (Lean.Name × Task (Except IO.Error CheckOutcome)))
  rejection : IO.Ref (Option ReplayRejection)

/-- The environment built so far and the names still to replay. -/
structure ReplayState where
  env : Lean.Kernel.Environment
  remaining : Lean.NameSet := {}
  pending : Lean.NameSet := {}
  postponedConstructors : Lean.NameSet := {}
  postponedRecursors : Lean.NameSet := {}

abbrev ReplayM := ReaderT ReplayContext <| StateRefT ReplayState IO

/-- Renders a kernel exception as the toolchain replay does. -/
def kernelMessage (ex : Lean.Kernel.Exception) : IO String :=
  ex.toMessageData {} |>.toString

/-- Moves a name still to be replayed from `remaining` to `pending`. -/
def isTodo (name : Lean.Name) : ReplayM Bool := do
  if (← get).remaining.contains name then
    modify fun s => { s with remaining := s.remaining.erase name, pending := s.pending.insert name }
    return true
  return false

/-- Kernel-checks one declaration against the environment that preceded it.
Written inline in `IO.asTask`, the check would run eagerly on the calling thread. -/
@[noinline] def checkDeclaration (before : Lean.Kernel.Environment) (decl : Lean.Declaration)
    (cancel : IO.CancelToken) : IO CheckOutcome := do
  match before.addDeclCore 0 0 decl (some cancel) with
  | .ok _ => return .accepted
  | .error .interrupted => return .cancelled
  | .error ex =>
    cancel.set
    return .rejected (← kernelMessage ex) (rejectionKind ex)

/-- Adds a declaration; a deferred check sees only the declarations added before it. -/
def addDecl (decl : Lean.Declaration) : ReplayM Unit := do
  let before := (← get).env
  match decl with
  | .defnDecl _ | .thmDecl _ | .opaqueDecl _ | .axiomDecl _ =>
    match before.addDeclWithoutChecking decl with
    | .error ex => throw <| .userError (← kernelMessage ex)
    | .ok env =>
      let cancel := (← read).cancel
      let check ← IO.asTask (checkDeclaration before decl cancel)
      let name := decl.getNames.headD .anonymous
      (← read).checks.modify (·.push (name, check))
      modify fun s => { s with env }
  | _ =>
    match before.addDeclCore 0 0 decl (cancelTk? := none) with
    | .ok env => modify fun s => { s with env }
    | .error ex =>
      let message ← kernelMessage ex
      if let some kind := rejectionKind ex then
        (← read).rejection.set (some ⟨decl.getNames.headD .anonymous, kind⟩)
      throw <| .userError message

/-- The constant `name` among those being replayed; a name the replay reaches but the replayed
    constants lack is an error naming it. -/
def replayedConstant (name : Lean.Name) : ReplayM Lean.ConstantInfo := do
  let some ci := (← read).newConstants[name]?
    | throw <| .userError s!"Constant {name} is not among the replayed constants"
  return ci

mutual
/-- Replays the constants a pending name uses, then the name itself. -/
partial def replayConstant (name : Lean.Name) : ReplayM Unit := do
  if ← isTodo name then
    let ci ← replayedConstant name
    replayConstants ci.getUsedConstantsAsSet
    -- A mutual block may already have replayed this name.
    if (← get).pending.contains name then
      try
        match ci with
        | .defnInfo info => addDecl (.defnDecl info)
        | .thmInfo info =>
          -- Duplicate theorems are skipped as in the toolchain replay.
          if let some (.thmInfo prior) := (← get).env.find? ci.name then
            if info.name == prior.name && info.type == prior.type &&
                info.levelParams == prior.levelParams && info.all == prior.all then
              return
          addDecl (.thmDecl info)
        | .axiomInfo info => addDecl (.axiomDecl info)
        | .opaqueInfo info => addDecl (.opaqueDecl info)
        | .inductInfo info =>
          let all ← info.all.mapM replayedConstant
          for o in all do
            modify fun s =>
              { s with remaining := s.remaining.erase o.name, pending := s.pending.erase o.name }
          let ctorInfo ← all.mapM fun ci => do
            let .inductInfo member := ci
              | throw <| .userError s!"Constant {ci.name} in the mutual block of {name} is not \
                  an inductive"
            pure (ci, ← member.ctors.mapM replayedConstant)
          for (_, ctors) in ctorInfo do
            for ctor in ctors do
              replayConstants ctor.getUsedConstantsAsSet
          let types : List Lean.InductiveType := ctorInfo.map fun ⟨ci, ctors⟩ =>
            { name := ci.name, type := ci.type,
              ctors := ctors.map fun ci => { name := ci.name, type := ci.type } }
          addDecl (.inductDecl info.levelParams info.numParams types false)
        -- Constructors and recursors must equal those the replayed inductives generate.
        | .ctorInfo info =>
          modify fun s =>
            { s with postponedConstructors := s.postponedConstructors.insert info.name }
        | .recInfo info =>
          modify fun s => { s with postponedRecursors := s.postponedRecursors.insert info.name }
        | .quotInfo _ =>
          replayConstant `Eq
          addDecl .quotDecl
        modify fun s => { s with pending := s.pending.erase name }
      catch ex =>
        throw <| .userError s!"while replaying declaration '{name}':\n{ex}"

/-- Replays a set of constants in dependency order. -/
partial def replayConstants (names : Lean.NameSet) : ReplayM Unit := do
  for n in names do replayConstant n
end

/-- Requires replayed constructors and recursors to equal those generated by their inductives. -/
def checkPostponed : ReplayM Unit := do
  for ctor in (← get).postponedConstructors do
    match (← get).env.find? ctor, (← read).newConstants[ctor]? with
    | some (.ctorInfo info), some (.ctorInfo info') =>
      if !(info == info') then
        (← read).rejection.set (some ⟨ctor, .constructorMismatch⟩)
        throw <| .userError s!"Invalid constructor {ctor}"
    | _, _ => throw <| .userError s!"No such constructor {ctor}"
  for recursor in (← get).postponedRecursors do
    match (← get).env.find? recursor, (← read).newConstants[recursor]? with
    | some (.recInfo info), some (.recInfo info') =>
      if !(info == info') then
        (← read).rejection.set (some ⟨recursor, .recursorMismatch⟩)
        throw <| .userError s!"Invalid recursor {recursor}"
    | _, _ => throw <| .userError s!"No such recursor {recursor}"

/-- Joins every deferred check and retains only the first terminal failure's classification. -/
def awaitChecks (checks : IO.Ref (Array (Lean.Name × Task (Except IO.Error CheckOutcome))))
    (rejection : IO.Ref (Option ReplayRejection)) : IO (Option String) := do
  let mut failure := none
  for (name, check) in ← checks.get do
    match ← IO.wait check with
    | .ok (.rejected message kind) =>
      if failure.isNone then rejection.set (kind.map fun kind => ⟨name, kind⟩)
      failure := failure <|> some s!"while replaying declaration '{name}':\n{message}"
    | .ok _ => pure ()
    | .error ex =>
      if failure.isNone then rejection.set none
      failure := failure <|> some s!"while replaying declaration '{name}':\n{ex}"
  return failure

/-- Kernel-checks every safe, total constant into `env`, accepting exactly what sequential replay
accepts.
Every deferred check has finished when this returns or throws, so imported regions may be freed. -/
def replay (newConstants : Std.HashMap Lean.Name Lean.ConstantInfo)
    (env : Lean.Kernel.Environment)
    (diagnostic : Option (IO.Ref (Option ReplayRejection)) := none) :
    IO Lean.Kernel.Environment := do
  let remaining := newConstants.fold (init := {}) fun remaining name ci =>
    if !ci.isUnsafe && !ci.isPartial then remaining.insert name else remaining
  let cancel ← IO.CancelToken.new
  let checks ← IO.mkRef #[]
  let rejection ← IO.mkRef none
  let awaitChecks := awaitChecks checks rejection
  let replayed ← try
      let (_, s) ← (do
          for n in remaining do replayConstant n
          checkPostponed : ReplayM Unit).run { newConstants, cancel, checks, rejection }
        |>.run { env, remaining }
      pure s.env
    catch ex =>
      cancel.set
      let sequential ← rejection.get
      discard awaitChecks
      if let some diagnostic := diagnostic then diagnostic.set sequential
      throw ex
  if let some failure ← awaitChecks then
    if let some diagnostic := diagnostic then diagnostic.set (← rejection.get)
    throw <| .userError failure
  return replayed

/-- Replays every target and exposes the checked environment while its imported regions live.
The callback flag excludes ambiguous ownership and duplicates whose selected proof body may differ.
The owner resolver identifies target and external declarations for request-local audit scopes.
The target owner map also enumerates every private, auxiliary and unused target declaration. -/
unsafe def withReplayedModules (args : List String)
    (checked : Lean.Kernel.Environment → Bool → (Lean.Name → Option Lean.Name) →
      Std.HashMap Lean.Name Lean.Name → IO Unit) :
    IO Unit := do
  let started ← IO.monoMsNow
  let names := args.map String.toName
  let targets : Lean.NameSet := names.foldl (·.insert ·) {}
  let mut imports : Std.HashMap Lean.Name Lean.Import := {}
  let mut constants : Std.HashMap Lean.Name Lean.ConstantInfo := {}
  let mut owners : Std.HashMap Lean.Name Lean.Name := {}
  let mut extraOwners : Std.HashMap Lean.Name Lean.Name := {}
  let mut unique := true
  for module in names do
    let (exported, complete) ← readReplayParts module
    for name in complete.extraConstNames do
      if let some owner := extraOwners[name]? then
        if owner != module then unique := false
      extraOwners := extraOwners.insert name module
    for dependency in exported.imports do
      unless targets.contains dependency.module do
        imports := imports.insert dependency.module <| match imports[dependency.module]? with
          | some prior => { prior with
              importAll := prior.importAll || dependency.importAll
              isExported := prior.isExported || dependency.isExported
              isMeta := prior.isMeta || dependency.isMeta }
          | none => dependency
    -- The most private part subsumes the others.
    for name in complete.constNames, ci in complete.constants do
      match constants[name]? with
      | some prior =>
        unique := false
        unless sameReplayTheorem prior ci do
          throw <| IO.userError s!"Constant {name} is declared by more than one replay target"
      | none =>
        constants := constants.insert name ci
        owners := owners.insert name module
  let external := imports.toArray.map (·.2) |>.qsort (·.module.toString < ·.module.toString)
  let (_, s) ← Lean.importModulesCore external (arts := (← sharedRootArtifacts)) |>.run
  let env ← Lean.finalizeImport s external {} 0 false false (isModule := true)
  try
    let imported := env.allImportedModuleNames
    -- Same-module auxiliaries retain their owner. Conflicting entries need the imported
    -- catalog's ownership precedence instead of a synthesized fused ownership map.
    for (name, owner) in extraOwners do
      if let some declaredOwner := owners[name]? then
        if owner != declaredOwner then unique := false
      else if (env.find? name).isSome then unique := false
    for (name, ci) in constants do
      if let some prior := env.find? name then
        unique := false
        -- Only identical theorems from untargeted modules may be skipped, as in per-module replay.
        let owner := (env.getModuleIdxFor? name).bind (imported[·.toNat]?)
        unless owner.any (!targets.contains ·) && sameReplayTheorem prior ci do
          throw <| IO.userError s!"Replay target constant {name} is already imported"
    let replayed ← replay constants env.toKernelEnv
    let ownerOf := fun name => owners[name]? <|>
      ((env.getModuleIdxFor? name).bind (imported[·.toNat]?))
    checked replayed unique ownerOf owners
  finally env.freeRegions
  let elapsed := (← IO.monoMsNow) - started
  for name in args do
    IO.println (Lean.Json.mkObj [("module", Lean.toJson name), ("joint", Lean.toJson true),
      ("milliseconds", Lean.toJson elapsed)]).compress

/-- Replays every target declaration against shared dependencies without loading extensions. -/
unsafe def replayModulesJointly (args : List String) : IO Unit := do
  Lean.initSearchPath (← Lean.findSysroot)
  withReplayedModules args fun _ _ _ _ => pure ()

/-- The prefix with the most repeated direct import entries across these targets. -/
private def repeatedImportPrefix (imports : Array (Array Lean.Import)) : Array Lean.Import :=
  Id.run do
    let mut edges : Std.HashMap (Nat × Lean.Import) (Nat × Nat) := {}
    let mut best := #[]
    let mut bestLength := 0
    let mut bestSavings := 0
    for entries in imports do
      let mut parent := 0
      for entry in entries, depth in [1:entries.size + 1] do
        let key := (parent, entry)
        let (child, previous) := edges[key]?.getD (edges.size + 1, 0)
        edges := edges.insert key (child, previous + 1)
        let savings := depth * previous
        if bestSavings < savings then
          best := entries
          bestLength := depth
          bestSavings := savings
        parent := child
    return best.extract 0 bestLength

/-- Loaded imports shared by precisely those targets whose first import records match. -/
private unsafe structure SharedImports where
  entries : Array Lean.Import
  state : Lean.ImportState
  regions : Lean.PtrSet Lean.CompactedRegion
  milliseconds : Nat

/-- Checks every target declaration against its own ordered imports. -/
@[noinline] private unsafe def replayPartsSeparately (exported complete : Lean.ModuleData)
    (common : Option SharedImports) (arts : Lean.NameMap Lean.ImportArtifacts) :
    IO (Except IO.Error Unit × Array Lean.CompactedRegion) := do
  let (_, state) ← match common with
    | some group =>
      let rest := exported.imports.extract group.entries.size exported.imports.size
      (Lean.importModulesCore rest (arts := arts)).run group.state
    | none => (Lean.importModulesCore exported.imports (arts := arts)).run
  let env ← Lean.finalizeImport state exported.imports {} 0 false false (isModule := true)
  let check : IO Unit := do
    let mut constants := {}
    for name in complete.constNames, ci in complete.constants do
      constants := constants.insert name ci
    discard <| env.toKernelEnv.replay constants
  let result ← check.toBaseIO
  -- The prefix owner releases its mappings after every sibling has returned.
  let regions := match common with
    | some group => env.header.regions.filter (!group.regions.contains ·)
    | none => env.header.regions
  return (result, regions)

/-- Releases the module's private imports after its dependent environment has gone out of scope. -/
private unsafe def checkSeparateParts (exported complete : Lean.ModuleData)
    (common : Option SharedImports) (arts : Lean.NameMap Lean.ImportArtifacts) : IO Unit := do
  let (verdict, regions) ← replayPartsSeparately exported complete common arts
  regions.forM Lean.CompactedRegion.free
  if let .error error := verdict then throw error

/-- Replays one module with the pinned toolchain's exact ordered imports and declarations. -/
unsafe def replayModuleSeparately (name : String) : IO Nat := do
  let started ← IO.monoMsNow
  let (exported, complete) ← readReplayParts name.toName
  checkSeparateParts exported complete none (← sharedRootArtifacts)
  return (← IO.monoMsNow) - started

/-- Retains a read failure for the corresponding verdict in the original request order. -/
private structure SeparateTarget where
  name : String
  parts : Except IO.Error (Lean.ModuleData × Lean.ModuleData)
  readMilliseconds : Nat

/-- Checks one group and retains each verdict at its request index. -/
private unsafe def checkGroup (targets : Array (Nat × SeparateTarget))
    (common : Option SharedImports) (arts : Lean.NameMap Lean.ImportArtifacts)
    (results : Array (Option (Except IO.Error Nat))) :
    IO (Array (Option (Except IO.Error Nat))) := do
  let tasks ← IO.mkRef #[]
  try
    for (index, target) in targets do
      let check : IO Nat := do
        let started ← IO.monoMsNow
        let (exported, complete) ← match target.parts with
          | .ok data => pure data
          | .error error => throw error
        checkSeparateParts exported complete common arts
        let checkMs := (← IO.monoMsNow) - started
        return target.readMilliseconds + (common.map (·.milliseconds)).getD 0 + checkMs
      let task ← IO.asTask check
      tasks.modify (·.push (index, task))
    let mut results := results
    for (index, task) in ← tasks.get do
      results := results.set! index (some (← IO.wait task))
    return results
  finally
    -- A failed launch must leave the shared regions alive until every check ends.
    for (_, task) in ← tasks.get do discard <| IO.wait task

/-- Emits each independent kernel result in its original request position. -/
private def writeSeparateResults (targets : Array SeparateTarget)
    (results : Array (Option (Except IO.Error Nat))) : IO UInt32 := do
  let mut failed := false
  for target in targets, result in results do
    let name := target.name
    let fields := [("module", Lean.toJson name)]
    match result with
    | some (.ok elapsed) =>
      IO.println (Lean.Json.mkObj (fields ++ [("milliseconds", Lean.toJson elapsed)])).compress
    | some (.error error) =>
      IO.println (Lean.Json.mkObj (fields ++ [("error", Lean.toJson (toString error))])).compress
      failed := true
    | none => throw <| IO.userError s!"Missing replay result for {name}"
  return if failed then 1 else 0

/-- Fully loads an exact prefix through the same toolchain importer used for every target. -/
private unsafe def loadSharedImports (entries : Array Lean.Import)
    (arts : Lean.NameMap Lean.ImportArtifacts) :
    IO (SharedImports × Lean.Environment) := do
  let started ← IO.monoMsNow
  let (_, state) ← (Lean.importModulesCore entries (arts := arts)).run
  let owner ← Lean.finalizeImport state entries {} 0 false false (isModule := true)
  let regions := owner.header.regions.foldl (·.insert ·) Lean.mkPtrSet
  return (⟨entries, state, regions, (← IO.monoMsNow) - started⟩, owner)

/-- Reports every independent module's kernel verdict in request order. -/
unsafe def replayModulesSeparately (args : List String) : IO UInt32 := do
  Lean.initSearchPath (← Lean.findSysroot)
  let arts ← sharedRootArtifacts
  let targets : Array SeparateTarget ← args.toArray.mapM fun name => do
    let started ← IO.monoMsNow
    let parts ← (readReplayParts name.toName).toBaseIO
    return ⟨name, parts, (← IO.monoMsNow) - started⟩
  let common := repeatedImportPrefix <| targets.filterMap fun target =>
    target.parts.toOption.map fun (exported, _) => exported.imports
  let (members, others) := (targets.mapIdx (fun index target => (index, target))).partition
    fun (_, target) => !common.isEmpty && target.parts.toOption.any fun (exported, _) =>
      common == exported.imports.extract 0 common.size
  -- Finish independent imports before reserving the common regions.
  let results ← checkGroup others none arts (.replicate targets.size none)
  if members.isEmpty then return ← writeSeparateResults targets results
  let shared ← (loadSharedImports common arts).toBaseIO
  let results ← match shared with
    | .ok (group, owner) =>
      try checkGroup members (some group) arts results
      finally owner.freeRegions
    | .error _ => checkGroup members none arts results
  writeSeparateResults targets results

/-- Stable protocol spellings for checking-boundary rejection kinds. -/
def RejectionKind.protocolName : RejectionKind → String
  | .unknownConstant => "unknownConstant"
  | .alreadyDeclared => "alreadyDeclared"
  | .declTypeMismatch => "declTypeMismatch"
  | .declHasMVars => "declHasMVars"
  | .declHasFVars => "declHasFVars"
  | .funExpected => "funExpected"
  | .typeExpected => "typeExpected"
  | .letTypeMismatch => "letTypeMismatch"
  | .exprTypeMismatch => "exprTypeMismatch"
  | .appTypeMismatch => "appTypeMismatch"
  | .invalidProj => "invalidProj"
  | .thmTypeIsNotProp => "thmTypeIsNotProp"
  | .constructorMismatch => "constructorMismatch"
  | .recursorMismatch => "recursorMismatch"

/-- Requires every complete declaration and mutual member to belong uniquely to this module. -/
unsafe def diagnosticConstants (complete : Lean.ModuleData) (env : Lean.Environment) :
    IO (Std.HashMap Lean.Name Lean.ConstantInfo) := do
  unless complete.constNames.size == complete.constants.size do
    throw <| IO.userError "Mismatched declaration inventory"
  let mut constants : Std.HashMap Lean.Name Lean.ConstantInfo := {}
  for name in complete.constNames, info in complete.constants do
    if name.isAnonymous || name != info.name || constants.contains name ||
        (env.find? name).isSome then
      throw <| IO.userError s!"Ambiguous declaration ownership: {name}"
    constants := constants.insert name info
  let mut extra : Std.HashSet Lean.Name := {}
  for name in complete.extraConstNames do
    if extra.contains name || (env.find? name).isSome then
      throw <| IO.userError s!"Ambiguous auxiliary ownership: {name}"
    extra := extra.insert name
  -- Shared physical tails retain their validated ownership for this module inventory.
  let mut checked : Lean.PtrSet (List Lean.Name) := Lean.mkPtrSet
  for (_, info) in constants do
    let mut members := info.all
    while !members.isEmpty do
      if checked.contains members then break
      let member := members.head!
      unless constants.contains member do
        throw <| IO.userError s!"Unowned mutual declaration: {member}"
      checked := checked.insert members
      members := members.tail!
    if let .inductInfo inductiveInfo := info then
      for ctor in inductiveInfo.ctors do
        unless constants.contains ctor do
          throw <| IO.userError s!"Unowned constructor: {ctor}"
  return constants

/-- Diagnoses one module against precisely its exported imports and complete declaration part. -/
unsafe def diagnoseModule (name : String) (arts : Lean.NameMap Lean.ImportArtifacts) :
    IO ReplayDiagnostic := do
  let operation : IO ReplayDiagnostic := do
    let (exported, complete) ← readReplayParts name.toName
    let (_, state) ← Lean.importModulesCore exported.imports (arts := arts) |>.run
    let env ← Lean.finalizeImport state exported.imports {} 0 false false (isModule := true)
    let check : IO ReplayDiagnostic := do
      let constants ← diagnosticConstants complete env
      let rejection ← IO.mkRef none
      try
        discard <| replay constants env.toKernelEnv (some rejection)
        return .accepted
      catch error =>
        if let some rejected ← rejection.get then
          if constants.contains rejected.declaration then return .rejected rejected
        return .unavailable (toString error)
    try check
    finally env.freeRegions
  try operation
  catch error => return .unavailable (toString error)

/-- Emits one strict diagnostic record for each unique target and a terminal completion record. -/
unsafe def diagnoseModules (targets : List String) : IO UInt32 := do
  Lean.initSearchPath (← Lean.findSysroot)
  let mut seen : Std.HashSet String := {}
  for target in targets do
    if target.isEmpty || seen.contains target then
      throw <| IO.userError "Diagnostic targets must be unique nonempty names"
    seen := seen.insert target
  let arts ← sharedRootArtifacts
  for target in targets do
    let outcome ← diagnoseModule target arts
    let fields := [("module", Lean.toJson target)]
    let result := match outcome with
      | .accepted => [("outcome", Lean.toJson "accepted")]
      | .unavailable message => [("outcome", Lean.toJson "unavailable"),
          ("error", Lean.toJson message)]
      | .rejected rejection => [("outcome", Lean.toJson "rejected"),
          ("declaration", Lean.toJson rejection.declaration.toString),
          ("kind", Lean.toJson rejection.kind.protocolName)]
    IO.println (Lean.Json.mkObj (fields ++ result)).compress
  IO.println (Lean.Json.mkObj [("complete", Lean.toJson true)]).compress
  return 0

end CIL.Replay
