import CIL.Safety.ProgramClosure
import Tests.Imports
import Tests.Support

/-! `AddTo(in a, in b, out res) { res = Sum(a, b); }` extracted alone, with its helper `Sum` at local index 1. -/
namespace Tests.Linking.Calls

open CIL CIL.Safety
open Tests.Imports.Calls (addContract AddInput rootContract root root_given)

@[cil_code] def addEntry : Method := {
  returnsValue := false, locals := [], links := [(3, .direct 1)], code :=
    [.ldarg 2, .ldarg 0, .ldarg 1, .call (Tests.callee 2) {}, .stind .i8, .ret] }
@[cil_code] def sumHelper : Method := { returnsValue := true, locals := [], code :=
  [.ldarg 0, .ldind .i8, .ldarg 1, .ldind .i8, .add, .ret] }
def addLib : Library := { entry := addEntry, helpers := [sumHelper] }
@[cil_code] def addProgram : CIL.Program := [addEntry, sumHelper]

theorem addLib_closed : Closed addLib.program := Closed.of_check (by decide)

/-- Proved on the library alone: the entry steps into its own helper at index 1. -/
theorem add_holds : addContract.Holds addProgram 0 := by
  rintro ⟨a, b, res, x, y⟩ m ⟨readA, readB, writable⟩
  dsimp only [addContract] at readA readB writable
  have entered : access m.enterActivation.enterActivation res 8 1 true = .ok () := writable
  obtain ⟨stored, wrote, store, readback⟩ := store_word64 (x + y) entered
  have fa := access_reference_valid _ _ _ _ _ (read_access readA)
  have fb := access_reference_valid _ _ _ _ _ (read_access readB)
  have fr := access_reference_valid _ _ _ _ _ writable
  have la := load_word64_of_read readA
  have lb := load_word64_of_read readB
  refine MethodContract.Holds.intro stored _
    ?_ ((Confined.enterActivation _ m).trans ((Confined.enterActivation _ _).trans
      (Confined.write wrote (by simp [addContract, numberBytes])))) ⟨rfl, readback⟩
  cil_checked_steps [fa, fb, fr, la, lb, store]

@[cil_code] def linked : CIL.Program := link Tests.Imports.Calls.Extracted.program [addLib]

/-- The entry fills import slot 0 at index 2 and its link to the helper is renamed from 1 to 3. -/
example : linked.map (fun body => body.links.flatMap (·.2.callees)) =
    [[2, 1], [], [3], []] := by decide

/-- `Root`'s conditional proof, discharged by the library proved alone and relocated. -/
theorem root_composed : rootContract.Holds linked root :=
  composed (specs := [addContract.relocatable]) (root_given.mono fun _ met => met 0 (by decide)) rfl
    (fun j bound => by cases j with | zero => exact addLib_closed | succ => simp at bound)
    (fun j bound _ => by cases j with | zero => exact add_holds | succ => simp at bound)

def relocatedCompletion : CIL.Program :=
  { code := [.ret], locals := [], returnsValue := false } ::
    linked.map (CIL.Method.relocate (fun index => index + 1))

theorem root_prefix_relocated : rootContract.Holds relocatedCompletion (root + 1) := by
  have imported : Tests.Imports.Calls.importsAdd linked :=
    add_holds.relocate (f := linkSlot Tests.Imports.Calls.Extracted.program [addLib] 0)
      addLib_closed (link_relocates Tests.Imports.Calls.Extracted.program [addLib] (j := 0) (by decide))
  apply MethodContract.relocateGiven (f := fun index => index + 1)
    root_given (link_links _ _) imported (Closed.of_check (by decide))
  intro index bound
  have found : linked[index]? = some (linked[index]'bound) := List.getElem?_eq_getElem bound
  change (linked.map (CIL.Method.relocate (fun index => index + 1)))[index]? =
    some ((linked[index]'bound).relocate (fun index => index + 1))
  rw [List.getElem?_map, found]
  rfl

#print axioms add_holds
#print axioms root_composed
#print axioms root_prefix_relocated

end Tests.Linking.Calls

/-! `Percent(v) => Check(v)` extracted alone, with the raising `Check` at local index 1. -/
namespace Tests.Linking.Outcomes

open CIL CIL.Safety
open Tests.Imports.Outcomes (percentContract rootContract strictRaises root root_given percentBody)

@[cil_code] def percentEntry : Method := { returnsValue := true, locals := [], code :=
  [.ldarg 0, .call (Tests.callee 1) {}, .ret], links := [(1, .direct 1)] }
def percentLib : Library := { entry := percentEntry, helpers := [percentBody] }
@[cil_code] def percentProgram : CIL.Program := [percentEntry, percentBody]

theorem percentLib_closed : Closed percentLib.program := Closed.of_check (by decide)

theorem checkSite.call : percentEntry.code[1]? = some (.call (Tests.callee 1)) := rfl

theorem check_holds : percentContract.Holds percentProgram 1 := by
  rintro v m -
  by_cases within : v ≤ 100
  · have bound : v ≤ 100#64 := within
    simp only [percentContract, within, ite_true]
    cil_contract_steps [bound]
    exact ⟨Confined.enterActivation _ m, _, rfl, rfl⟩
  · have bound : ¬ v ≤ 100#64 := within
    simp only [percentContract, within, ite_false]
    cil_raise_steps [bound]

/-- The helper's raise propagates through the entry's local call. -/
theorem percent_holds : percentContract.Holds percentProgram 0 := by
  rintro v m -
  by_cases within : v ≤ 100
  · simp only [percentContract, within, ite_true]
    cil_contract_steps []
    cil_outcome_call check_holds v at checkSite []
    · trivial
    · simp only [percentContract, within, ite_true]
    intro m1 out call
    have same := call.post
    subst out
    cil_contract_steps []
    exact MethodContract.Holds.returns ((Confined.enterActivation _ m).trans call.framed) rfl
  · simp only [percentContract, within, ite_false]
    cil_raise_steps []
    cil_outcome_raise check_holds v at checkSite []
    · trivial
    · simp only [percentContract, within, ite_false]

@[cil_code] def linked : CIL.Program := link Tests.Imports.Outcomes.Extracted.program [percentLib]

example : linked.map (fun body => body.links.flatMap (·.2.callees)) =
    [[1], [2], [3], []] := by decide

theorem root_composed : rootContract.Holds linked root :=
  composed (specs := [percentContract.relocatable]) (root_given.mono fun _ met => met 0 (by decide)) rfl
    (fun j bound => by cases j with | zero => exact percentLib_closed | succ => simp at bound)
    (fun j bound _ => by cases j with | zero => exact percent_holds | succ => simp at bound)

def relocatedCompletion : CIL.Program :=
  { code := [.ret], locals := [], returnsValue := false } ::
    linked.map (CIL.Method.relocate (fun index => index + 1))

theorem root_prefix_relocated : rootContract.Holds relocatedCompletion (root + 1) := by
  have imported : Tests.Imports.Outcomes.importsPercent linked :=
    percent_holds.relocate (f := linkSlot Tests.Imports.Outcomes.Extracted.program [percentLib] 0)
      percentLib_closed (link_relocates Tests.Imports.Outcomes.Extracted.program [percentLib] (j := 0) (by decide))
  apply OutcomeContract.relocateGiven (f := fun index => index + 1)
    root_given (link_links _ _) imported (Closed.of_check (by decide))
  intro index bound
  have found : linked[index]? = some (linked[index]'bound) := List.getElem?_eq_getElem bound
  change (linked.map (CIL.Method.relocate (fun index => index + 1)))[index]? =
    some ((linked[index]'bound).relocate (fun index => index + 1))
  rw [List.getElem?_map, found]
  rfl

/-- The relocated helper's exception reaches `Root` through two relocated calls. -/
example (m : CIL.Safety.Memory) : Raises linked root [.scalar (.i64 101)] m
    (.runtime .argumentOutOfRange) :=
  root_composed.raising (input := 101) trivial (by simp only [rootContract, strictRaises]; decide)

/-- Two libraries: entries fill slots 0 and 1, then each library's helpers follow in order. -/
example : (link [] [Tests.Linking.Calls.addLib, percentLib]).map
    (fun body => body.links.flatMap (·.2.callees)) =
    [[2], [3], [], []] := by decide

#print axioms check_holds
#print axioms percent_holds
#print axioms root_composed
#print axioms root_prefix_relocated

end Tests.Linking.Outcomes

/-! A caller imports a library that unwinds a divide by zero through a finally and a catch. -/
namespace Tests.Linking.Handlers

open CIL CIL.Safety

/-- The inner finally stores the cleanup value before the outer catch resumes execution. -/
private def library (cleanup : W32) : Library where
  entry := {
    code := [.ldc_i4 1, .ldc_i4 0, .div, .pop, .leave 10, .ldc_i4 cleanup, .stloc 0,
      .endfinally, .pop, .leave 10, .ldloc 0, .ret]
    locals := [.i32 0], localKinds := [.word32], returnsValue := true
    handlers := [⟨0, 5, 5, 8, .finally⟩, ⟨0, 8, 8, 10,
      .catch (.atom Extraction.runtimeScope "System.DivideByZeroException" .classType)⟩] }

/-- The caller forwards the result of the only imported method. -/
private def caller : Method := {
  code := [.call (Tests.callee 0) {}, .ret], links := [(0, .direct 1)]
  locals := [], returnsValue := true }

/-- The method returns the cleanup marker and preserves every prior allocation. -/
private def marker (start : CIL.Safety.Memory) : MethodContract Unit where
  args _ := []
  pre _ initial := initial = start
  footprint _ := []
  post _ _ _ values := values = [.scalar (.i32 7)]

/-- The typed handler catches the re-raised fault and returns the finally's store. -/
private theorem cleanup_holds :
    (marker Memory.empty.enterActivation).Holds (library 7).program 0 := by
  rintro _ _ rfl
  refine MethodContract.Holds.intro _ [.scalar (.i32 7)] ⟨16, rfl⟩ ?_ rfl
  constructor
  · decide +kernel
  all_goals
    intro id bound
    have zero : id = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ bound)
    subst id
    intros
    rfl
#print axioms cleanup_holds

/-- Restricting to the entry's singleton closure keeps both handlers when the leaf moves. -/
theorem cleanup_leaf :
    (marker Memory.empty.enterActivation).Holds [caller, (library 7).entry] 1 :=
  cleanup_holds.of_leaf_body (body := (library 7).entry) rfl rfl rfl
#print axioms cleanup_leaf

/-- The caller proof uses only the import contract at its slot. -/
private theorem caller_given :
    HoldsGiven [caller] (Imports [caller] [(marker Memory.empty.enterActivation).relocatable])
      (fun linked => (marker Memory.empty).Holds linked 0) := by
  rintro linked links imports input _ rfl
  have found : linked[0]? = some caller := links.found rfl
  have holds : (marker Memory.empty.enterActivation).Holds linked 1 := imports 0 (by decide)
  apply WP.enter found (by rfl) (by rfl)
  apply WP.call found (by rfl) (by cil_checked_step []) (holds input _ rfl)
  rintro final values ⟨framed, output, rfl, rfl⟩
  apply WP.returned found (by rfl) (by cil_checked_step []) (by rfl)
  exact ⟨framed.fromEntered, _, rfl, rfl⟩
#print axioms caller_given

/-- The closed library fulfils the import after its entry moves from index zero to one. -/
theorem caller_composed : (marker Memory.empty).Holds (link [caller] [library 7]) 0 :=
  composed caller_given rfl
    (fun j bound => by cases j with
      | zero => exact Closed.of_check (lib := (library 7).program) (by decide)
      | succ => simp at bound)
    (fun j bound _ => by cases j with
      | zero => exact cleanup_holds
      | succ => simp at bound)
#print axioms caller_composed

/-- Changing only the finally's constant changes the linked caller's actual return. -/
theorem changed_cleanup : (marker Memory.empty).Refuted (link [caller] [library 8]) 0 :=
  .of_return (input := ()) (initial := Memory.empty) rfl
    (rfl : invoke (link [caller] [library 8]) 16 0 [] Memory.empty = .ok _)
    (by
      rintro ⟨-, _, rfl, wrong⟩
      exact (by decide : [Safety.Value.scalar (.i32 8)] ≠ [.scalar (.i32 7)]) wrong)
#print axioms changed_cleanup

end Tests.Linking.Handlers

/-! A relocated body renames its link table and keeps its code. -/
namespace Tests.Linking.Links

open CIL

def body : Method := {
  code := [.ldarg 0, .call (Tests.callee 1) {}, .pop, .callvirt (.arity 0),
    .newobj (.arity 0), .ret]
  links := [(1, .direct 1), (3, .virtual [(.void, 2)]), (4, .aggregate 3 8)]
  locals := [], returnsValue := false }

/-- Direct, virtual and aggregate entries all move by the renaming. -/
example : (body.relocate (· + 10)).links =
    [(1, .direct 11), (3, .virtual [(.void, 12)]), (4, .aggregate 13 8)] := rfl

/-- The pcs of the entries stay. -/
example : (body.relocate (· + 10)).links.map Prod.fst = body.links.map Prod.fst := rfl

example : (body.relocate (· + 10)).linkAt 1 = some (.direct 11) := rfl

/-- A relocated catalog keeps its identities and renames only the body indices. -/
example (identity : ManagedIdentity) :
    (Link.indirect [⟨identity, 2⟩]).relocate (· + 5) = .indirect [⟨identity, 7⟩] := rfl

/-- The code, operands included, is unchanged, since a call reads its target from the table. -/
example : (body.relocate (· + 10)).code = body.code := rfl

/-- An address that the root discards reaches no callee, even when the target has a body. -/
theorem discarded_address_closure :
    let root : Method :=
      { code := [.ldftn ⟨"T", 1, []⟩ ⟨.void, []⟩, .pop, .ret],
        links := [(0, .address 1)], locals := [], returnsValue := false }
    (Program.closure [root, body] 0).map Prod.snd = some [0] := rfl
#print axioms discarded_address_closure

end Tests.Linking.Links

/-! How a proof reads `linkAt` for an extracted method, a template and a literal body. -/
namespace Tests.Linking.Resolution

open CIL

/-- The link of the call at pc 1, named and tagged as an extraction names it. -/
@[cil_code] def callLink : Link := .direct 3

/-- An extraction's method: its table and call-site fact are generated, with the table explicit. -/
def extracted : Method := {
  code := [.ldarg 0, .call (Tests.callee 1) {}, .pop, .ret], locals := [], returnsValue := false
  links := [(1, callLink)] }

/-- The generated fact of the table. -/
@[cil_code] theorem extracted_links : extracted.links = [(1, callLink)] := rfl

/-- The generated fact of the call site at pc 1. -/
@[cil_code] theorem extracted_link1 : extracted.linkAt 1 = some callLink := rfl

/-- A call site: the generated fact and the tagged link definition reach the constructor, so the
    match of a stepping-style read reduces under `simp only [cil_code]`. -/
example : (match extracted.linkAt 1 with | some (.direct callee) => callee | _ => 0) = 3 := by
  simp only [cil_code]

/-- A pc that is not a call site: no fact exists, and the table is read by the listed keys. -/
example : extracted.linkAt 0 = none :=
  Method.linkAt_of_unlisted (by simp [extracted_links])

/-- The same read through a scan of the table, which is bounded by the number of calls. -/
example : extracted.linkAt 2 = none := by
  simp [Method.linkAt, linkLookup, extracted_links]

/-- A literal body states the link of its call, which its code does not imply. -/
def literal : Method := {
  code := [.ldarg 0, .call (Tests.callee 1) {}, .pop, .ret], links := [(1, .direct 3)],
  locals := [], returnsValue := false }

/-- Link facts for a literal virtual call come from the explicit table. -/
def virtualBody : Method :=
  { code := [.ldarg 0, .callvirt (.arity 0), .pop, .ret], locals := [],
    links := [(1, .virtual [(.void, 3)])], returnsValue := false }

cil_instruction_equations virtualBody

example : virtualBody.linkAt 1 = some (.virtual [(.void, 3)]) := virtualBody_link1

example : virtualBody.linkAt 0 = none := rfl

/-- A literal table is read by evaluation. -/
example : literal.linkAt 1 = some (.direct 3) := rfl

example : literal.linkAt 0 = none := Method.linkAt_of_unlisted (by decide)

/-- A template body takes its callee as a parameter, so its read stays symbolic. -/
def template (profile : FeatureProfile) (callee : Nat) : Method := {
  profile, code := [.ldarg 0, .call (Tests.callee 1) {}, .pop, .ret],
  links := [(1, .direct callee)], locals := [], returnsValue := false }

example (profile : FeatureProfile) (callee : Nat) :
    (template profile callee).linkAt 1 = some (.direct callee) := rfl

example (profile : FeatureProfile) (callee : Nat) : (template profile callee).linkAt 2 = none :=
  Method.linkAt_of_unlisted (by simp [template])

/-- A body built with `withCode` clears all pc-indexed links. -/
example : (literal.withCode [.call (Tests.callee 0), .ret]).linkAt 0 = none := rfl

end Tests.Linking.Resolution
