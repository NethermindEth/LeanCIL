import CIL
import CIL.Embedding.Tactic
import CIL.Observe
import CIL.Safety.AllocationRefinement
import CIL.Safety.Embedding.AppendLocals
import CIL.Safety.Embedding.Contracts
import CIL.Safety.Embedding.DeadLocals
import CIL.Safety.Embedding.Outcomes
import CIL.Safety.Embedding.Suffix
import CIL.Safety.LoopScaffold
import CIL.Safety.RenamedConfinement
import StrictBinding
import Tests.ImportOrder.Left
import Tests.ImportOrder.Right

/-!
# Independence of the library from its import order

Among simp rules, simprocs and instances of equal priority, the order in which their modules were
loaded decides which one Lean tries first. Two rules for one term in modules that do not import each
other would make proofs depend on the order of the imports in `CIL.lean` and in a consumer. This
module fails to build when the library has such a pair. Keep one of the two rules, or give a simp
rule or an instance an explicit priority.

The imports cover the modules `import CIL` loads and the ones a proof imports by name. Add a new
module of the second kind here. The modules of the olean auditor are outside the check, and so are
pairs with both rules in Lean's own modules.
-/

namespace Tests.ImportOrder
open Lean Meta

/-- A rule as the module that registers it exports it. -/
structure Registration where
  /-- The simp set or simproc set with its phase, or the instance table. -/
  table : String
  rule : Name
  keys : List DiscrTree.Key
  priority : Nat
  /-- The namespace to open before the rule applies, for a scoped rule. -/
  scope : Option Name
  /-- The index of the registering module among the loaded modules. -/
  module : Nat
  deriving Inhabited

/-- A key path without its first `count` subterms. -/
def dropSubterms : Nat → List DiscrTree.Key → List DiscrTree.Key
  | 0, keys => keys
  | _, [] => []
  | count + 1, key :: keys => dropSubterms (count + key.arity) keys

/-- Whether some term matches both key paths. -/
partial def matchSameTerm : List DiscrTree.Key → List DiscrTree.Key → Bool
  | .star :: left, right => matchSameTerm left (dropSubterms 1 right)
  | left, .star :: right => matchSameTerm (dropSubterms 1 left) right
  | leftKey :: left, rightKey :: right => leftKey == rightKey && matchSameTerm left right
  | _, _ => true

/-- For each loaded module, a bit set of the modules it imports, directly or not. -/
def importClosures (env : Environment) : Array Nat :=
  env.header.moduleData.foldl (init := #[]) fun closures data =>
    closures.push <| data.imports.foldl (init := 0) fun closure imported =>
      match env.getModuleIdx? imported.module with
      | some index => closure ||| closures[index.toNat]! ||| (1 <<< index.toNat)
      | none => closure

/-- The phase suffix of a table's name. Each phase of a set has its own discrimination tree. -/
def phase (post : Bool) : String := if post then "" else " before subterms"

/-- Every rule the loaded modules register in a simp set, a simproc set or the instance table. -/
def registrations : CoreM (Array Registration) := do
  let env ← getEnv
  let unscoped {α : Type} : ScopedEnvExtension.Entry α → Option Name × α
    | .global entry => (none, entry)
    | .scoped scope entry => (some scope, entry)
  let mut found := #[]
  for module in [0:env.header.moduleNames.size] do
    for (set, extension) in (← simpExtensionMapRef.get).toList do
      for entry in extension.ext.getModuleEntries env module do
        let (scope, .thm rule) := unscoped entry | continue
        found := found.push {
          table := s!"{set}{phase rule.post}", rule := rule.origin.key, keys := rule.keys.toList
          priority := rule.priority, scope, module }
    for (set, extension) in (← Simp.simprocExtensionMapRef.get).toList do
      for entry in extension.ext.getModuleEntries env module do
        let (scope, rule) := unscoped entry
        found := found.push {
          table := s!"{set}{phase rule.post}", rule := rule.declName, keys := rule.keys.toList
          priority := eval_prio default, scope, module }
    for entry in instanceExtension.ext.getModuleEntries env module do
      let (scope, rule) := unscoped entry
      found := found.push {
        table := "instance", rule := rule.globalName?.getD .anonymous, keys := rule.keys.toList
        priority := rule.priority, scope, module }
  return found

/-- Whether the order of two modules decides which of their rules Lean tries first. A rule both
    modules register keeps the priority of the later one. -/
def orderDecides (left right : Registration) : Bool :=
  left.scope == right.scope && matchSameTerm left.keys right.keys &&
    if left.rule == right.rule then left.priority != right.priority
    else left.priority == right.priority

/-- The pairs among `rules` whose order only the import order fixes, with at least one rule from an
    `audited` module. -/
def orderDependentPairs (env : Environment) (rules : Array Registration)
    (audited : Name → Bool) : Array String := Id.run do
  let modules := env.header.moduleNames
  let closures := importClosures env
  let imports (importer imported : Nat) : Bool := closures[importer]!.testBit imported
  let mut groups : Std.HashMap (String × DiscrTree.Key) (Array Registration) := {}
  for rule in rules do
    -- Lean returns rules whose pattern is a variable before all others, in any import order.
    groups := groups.alter (rule.table, rule.keys.headD .star) fun group =>
      some ((group.getD #[]).push rule)
  let mut pairs := #[]
  for (_, group) in groups do
    for left in group.filter (audited modules[·.module]!) do
      for right in group do
        -- Two audited rules meet twice; the one of the earlier module is `left`.
        if audited modules[right.module]! && right.module ≤ left.module then continue
        if left.module == right.module || imports left.module right.module ||
          imports right.module left.module then continue
        if orderDecides left right then
          pairs := pairs.push <| s!"{left.table}: {left.rule} in {modules[left.module]!} and " ++
            s!"{right.rule} in {modules[right.module]!}"
  return pairs.qsort (· < ·)

/-- The pairs the two seeded modules hold. Their `successor` rules are absent, since the priorities
    order them, and `Nat.zero_add` is present, since the later module decides its priority. -/
def seededPairs : Array String :=
  let pair (table left right : String) :=
    s!"{table}: {left} in Tests.ImportOrder.Left and {right} in Tests.ImportOrder.Right"
  let rules (table rule : String) :=
    pair table s!"Tests.ImportOrder.Left.{rule}" s!"Tests.ImportOrder.Right.{rule}"
  #[pair "cil_step" "Nat.zero_add" "Nat.zero_add", rules "cil_step" "predecessor",
    rules "cil_step_proc" "visit", rules "instance" "element", rules "simp" "predecessor"]

run_meta
  let env ← getEnv
  let rules ← registrations
  let seeded := orderDependentPairs env rules (·.getPrefix == `Tests.ImportOrder)
  unless seeded == seededPairs do
    throwError "The seeded modules hold these pairs:\n{"\n".intercalate seeded.toList}"
  let found := orderDependentPairs env rules fun module =>
    module.getRoot matches `CIL | `StrictBinding
  unless found.isEmpty do
    throwError "The import order decides which rule applies:\n{"\n".intercalate found.toList}"

end Tests.ImportOrder
