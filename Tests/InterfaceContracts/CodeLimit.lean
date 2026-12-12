import ExtractedImports

/-! The proof of `Rules.CodeLimit(spec) => spec.IsEip155Enabled ? spec.MaxCodeSize : 0` from the
    contracts the caller assumes of every `IReleaseSpec` implementation. The getters' bodies are
    never seen: each `callvirt` checks its receiver for null and then runs the slot whose assumed
    contract `Extracted.ImportsHold` names. -/

namespace InterfaceFixture.CodeLimit
open CIL.Safety

/-- `CodeLimit` returns a non-negative limit and changes no memory. -/
def limit : MethodContract Reference CIL.W32 where
  args receiver := [.object (.address receiver)]
  results value := [.scalar (.i32 value)]
  pre receiver memory := Contracts.Live receiver memory
  footprint _ := []
  post _ initial final value := final = initial ∧ 0 ≤ value.toInt

/-- Whatever flag the first getter returns, the result is zero or a size the second allows. -/
theorem correctness : HoldsGiven Extracted.program Extracted.ImportsHold
    (fun linked => limit.Holds linked 0) := by
  intro linked links imported receiver memory live
  obtain ⟨enabled, size⟩ :
      Contracts.eip155.Holds linked 1 ∧ Contracts.maxCodeSize.Holds linked 2 := imported
  have found : linked[0]? = some Extracted.method0 := links.found Extracted.program_method0
  have formed : formObject memory (.address receiver) = .ok (.object (.address receiver)) := live
  dsimp only [limit, MethodContract.Returns]
  apply WP.enter found (by cil_checked_side [formed]) (by rfl)
  apply WP.step found Extracted.method0_instruction0 (by cil_checked_step [formed])
  apply WP.call found Extracted.method0_instruction1
    (by cil_checked_step [formed, Contracts.eip155]) (enabled receiver memory live)
  rintro final values ⟨-, flag, rfl, rfl⟩
  by_cases zero : flag = 0
  · subst zero
    apply WP.step found Extracted.method0_instruction2 (by cil_checked_step [])
    apply WP.step found Extracted.method0_instruction3 (by cil_checked_step [])
    apply WP.returned found Extracted.method0_instruction4 (by cil_checked_step []) (by rfl)
    exact ⟨Confined.refl _ _, 0, rfl, rfl, by decide⟩
  · apply WP.step found Extracted.method0_instruction2 (by cil_checked_step [zero])
    have taken : (flag != 0) = true := by simpa using zero
    simp only [taken, ite_true]
    apply WP.step found Extracted.method0_instruction5 (by cil_checked_step [formed])
    apply WP.call found Extracted.method0_instruction6
      (by cil_checked_step [formed, Contracts.maxCodeSize]) (size receiver final live)
    rintro final values ⟨-, value, rfl, rfl, bounded⟩
    apply WP.returned found Extracted.method0_instruction7 (by cil_checked_step []) (by rfl)
    exact ⟨Confined.refl _ _, value, rfl, rfl, bounded⟩
#print axioms correctness

/-- A null receiver throws `NullReferenceException` at the first `callvirt`, before any
    implementation runs; no assumed contract is needed. -/
theorem null_throws (memory : Memory) :
    invoke Extracted.program 10 0 [.object .null] memory =
      .error ⟨0, 1, .thrown .nullReference⟩ := by
  cil_checked_steps
#print axioms null_throws

end InterfaceFixture.CodeLimit
