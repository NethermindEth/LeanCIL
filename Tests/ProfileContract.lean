import CIL.Safety.ProfileContract
import CIL.Safety.ProgramClosure
import Tests.Support
import Tests.Support.IntrinsicMethods

/-! A contract proved once under one feature profile and carried to other profiles by
    `MethodContract.Holds.reprofile` and its outcome forms, with the profile agreement decided
    from the flags the program reads. A method that tests AVX2 returns `1` exactly where AVX2
    is on, so the transport must reach profiles that agree on AVX2 and no profile that does
    not. The programs are synthetic stand-ins for extractions. -/
namespace Tests.ProfileContract

open CIL CIL.Safety

/-- x86-64-v3: the profile the program is proved under. -/
def avx2Profile : FeatureProfile := {
  architecture := .x64, x86Base64 := true, sse2 := true, ssse3 := true, sse41 := true,
  sse42 := true, avx := true, avx2 := true, bmi1 := true, bmi2 := true,
  vector128Accelerated := true, vector256Accelerated := true }

/-- x86-64-v4: agrees with `avx2Profile` on AVX2 and turns on AVX-512. -/
def avx512Profile : FeatureProfile :=
  { avx2Profile with avx512F := true, avx512FVL := true, avx512DQ := true, avx512DQVL := true }

/-- x86-64-v3 with 256-bit vectors disabled: agrees on AVX2, differs in acceleration. -/
def narrowProfile : FeatureProfile := { avx2Profile with vector256Accelerated := false }

/-- The x86-64-v2 baseline: AVX2 is off, so the feature test answers differently. -/
def baselineProfile : FeatureProfile :=
  { architecture := .x64, x86Base64 := true, sse2 := true, ssse3 := true, sse41 := true,
    sse42 := true, vector128Accelerated := true }

/-- Every profile the contract is carried between is a supported runtime configuration. -/
theorem profiles_valid : avx2Profile.Valid ∧ avx512Profile.Valid ∧ narrowProfile.Valid ∧
    baselineProfile.Valid := by decide

/-- Method 0 is `IsSupported(Avx2) ? 1 : 0`; method 1 always throws. Both use `avx2Profile`. -/
@[cil_code] def program : Program :=
  [{ profile := avx2Profile, returnsValue := true, locals := [],
     code := [.call (Tests.supportedGetter "X86.Avx2"), .ret] },
   { profile := avx2Profile, returnsValue := false, locals := [],
     code := [.throw (some .notSupported)] }]

/-- Calling with no arguments returns `1` and changes no memory. -/
def avx2Contract : MethodContract Unit where
  args _ := []
  pre _ _ := True
  footprint _ := []
  post _ _ _ values := values = [.scalar (.i32 1)]

/-- Every method of `program` uses `avx2Profile`. -/
theorem uniform : ∀ body ∈ program, body.profile = avx2Profile := by decide

/-- Under `avx2Profile` the method returns `1`; the only proof that steps the body. -/
theorem avx2_holds : avx2Contract.Holds program 0 := by
  rintro - memory -
  refine MethodContract.Holds.intro memory.enterActivation _ ?_
    (Confined.enterActivation _ memory) rfl
  cil_checked_steps [program, avx2Profile]

/-- The contract holds on x86-64-v4, with agreement checked by `decide`. -/
theorem avx512_holds : avx2Contract.Holds (reprofile program avx512Profile) 0 :=
  avx2_holds.reprofile avx2Profile uniform (Program.ProfileAgreement.of_flags _ _ _ (by decide))

/-- The contract holds with 256-bit vectors disabled; the uniformity side is decided inline. -/
theorem narrow_holds : avx2Contract.Holds (reprofile program narrowProfile) 0 :=
  avx2_holds.reprofile avx2Profile (by decide)
      (Program.ProfileAgreement.of_flags _ _ _ (by decide))

/-- The same bodies written with their own profile, as a per-profile extraction would be. -/
@[cil_code] def avx512Program : Program :=
  [{ profile := avx512Profile, returnsValue := true, locals := [],
     code := [.call (Tests.supportedGetter "X86.Avx2"), .ret] },
   { profile := avx512Profile, returnsValue := false, locals := [],
     code := [.throw (some .notSupported)] }]

/-- A per-profile program is certified once it is shown to be the reprofiling. -/
theorem extraction_holds : avx2Contract.Holds avx512Program 0 := by
  rw [show avx512Program = reprofile program avx512Profile from rfl]
  exact avx512_holds

/-- One statement covers every profile with AVX2 on, whatever else it enables. -/
theorem avx2_family_holds (target : FeatureProfile) (wide : target.avx2 = true) :
    avx2Contract.Holds (reprofile program target) 0 :=
  avx2_holds.reprofile avx2Profile uniform (Program.ProfileAgreement.of_flags _ _ _ (by
    change ∀ f ∈ [Feature.avx2], avx2Profile.evaluate f = target.evaluate f
    simpa [avx2Profile, FeatureProfile.evaluate] using wide.symm))

/-- The normal-return outcome form carries over: method 0 never raises. -/
theorem outcome_holds :
    ({ avx2Contract with raises := fun _ _ => none } : OutcomeContract Unit).Holds
      (reprofile program narrowProfile) 0 :=
  avx2_holds.outcomes.reprofile avx2Profile uniform
      (Program.ProfileAgreement.of_flags _ _ _ (by decide))

/-- Method 1 raises `PlatformNotSupportedException` and returns nothing. -/
def throwContract : OutcomeContract Unit where
  args _ := []
  pre _ _ := True
  footprint _ := []
  post _ _ _ _ := False
  raises _ _ := some (.runtime .notSupported)

/-- Under `avx2Profile` method 1 raises the named exception. -/
theorem throw_holds : throwContract.Holds program 1 := by
  rintro - memory -
  cil_raise_steps []

/-- The raising branch carries over, as an outcome and with the CLR-named exception. -/
theorem throw_transported : throwContract.Holds (reprofile program avx512Profile) 1 ∧
    throwContract.HoldsCLR (reprofile program narrowProfile) 1 :=
  ⟨throw_holds.reprofile avx2Profile uniform (Program.ProfileAgreement.of_flags _ _ _ (by decide)),
    throw_holds.clr.reprofile avx2Profile uniform
        (Program.ProfileAgreement.of_flags _ _ _ (by decide))⟩

/-- `avx2Contract` with a precondition that reads the program's static descriptors. -/
def staticContract (descriptors : List StaticDescriptor) : MethodContract Unit :=
  { avx2Contract with pre := fun _ memory => StaticWorldValid descriptors memory }

/-- `throwContract` with a precondition that reads the program's static descriptors. -/
def staticThrowContract (descriptors : List StaticDescriptor) : OutcomeContract Unit :=
  { throwContract with pre := fun _ memory => StaticWorldValid descriptors memory }

/-- Descriptor-indexed contracts are stated for the target program's own descriptors. -/
theorem statics_transported :
    (staticContract (programStaticDescriptors (reprofile program avx512Profile))).Holds
      (reprofile program avx512Profile) 0 ∧
    (staticThrowContract (programStaticDescriptors (reprofile program avx512Profile))).Holds
      (reprofile program avx512Profile) 1 :=
  ⟨MethodContract.Holds.reprofile_statics staticContract avx2Profile uniform
      (Program.ProfileAgreement.of_flags _ _ _ (by decide))
      (fun input memory _ => avx2_holds input memory trivial),
    OutcomeContract.Holds.reprofile_statics staticThrowContract avx2Profile
      uniform
      (Program.ProfileAgreement.of_flags _ _ _ (by decide))
      (fun input memory _ => throw_holds input memory trivial)⟩

/-- The agreement check is not vacuous: it rejects a profile that answers AVX2 differently. -/
theorem baseline_disagrees : ¬ ∀ featureId ∈ program.profileReads,
    avx2Profile.evaluate featureId = baselineProfile.evaluate featureId := by decide

/-- A memory with no allocations; the method reads none, so it shows the difference. -/
def emptyMemory : CIL.Safety.Memory :=
  { allocations := fun _ => none, cells := fun _ _ => ⟨0, false⟩, views := [], nextIdentity := 0 }

/-- The contract really depends on AVX2: on the baseline the method returns `0`. -/
theorem baseline_rejected : avx2Contract.Refuted (reprofile program baselineProfile) 0 := by
  have baselineRun :
      CIL.Safety.invoke (reprofile program baselineProfile) 10 0 [] emptyMemory =
        Except.ok (emptyMemory.enterActivation, [.scalar (.i32 0)]) := by
    cil_checked_steps [reprofile, program, baselineProfile]
  refine .of_return (input := ()) (initial := emptyMemory) trivial baselineRun ?_
  rintro ⟨-, out, encoded, returned⟩
  simp only [avx2Contract] at encoded returned
  subst returned
  simp at encoded

/-- An AVX-512 DQ multiply needs four flags, all of which the agreement check reads. -/
def intrinsicProgram : Program :=
  [{ profile := avx512Profile, returnsValue := true, locals := [],
     code := [.ldarg 0, .ldarg 1, .call Tests.IntrinsicMethods.multiplyLow, .ret] }]

/-- Profiles that agree on the four flags agree on the multiply. -/
theorem intrinsic_agrees : intrinsicProgram.ProfileAgreement avx512Profile
    { avx512Profile with vector256Accelerated := false } :=
  Program.ProfileAgreement.of_flags _ _ _ (by decide)

/-- Turning off only the VL extension changes availability, and the check sees it. This
    profile is not `Valid`; it isolates one of the four flags. -/
theorem intrinsic_check_rejects : ¬ ∀ featureId ∈ intrinsicProgram.profileReads,
    avx512Profile.evaluate featureId =
      ({ avx512Profile with avx512DQVL := false } : FeatureProfile).evaluate featureId := by
  decide

/-- The rejection is real: the two profiles disagree on the multiply's availability. -/
theorem intrinsic_disagrees : ¬ intrinsicProgram.ProfileAgreement avx512Profile
    { avx512Profile with avx512DQVL := false } := by
  intro agreement
  have available := agreement _ (List.mem_singleton_self _) (.call Tests.IntrinsicMethods.multiplyLow)
    (by simp)
  have enabled := available _ (Tests.IntrinsicMethods.multiplyLow_model _)
  change true = false at enabled
  contradiction

/-- info: 'Tests.ProfileContract.uniform' depends on axioms: [propext] -/
#guard_msgs in #print axioms uniform
/--
info: 'Tests.ProfileContract.avx2_holds' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms avx2_holds
/--
info: 'Tests.ProfileContract.avx512_holds' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms avx512_holds
/--
info: 'Tests.ProfileContract.narrow_holds' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms narrow_holds
/--
info: 'Tests.ProfileContract.extraction_holds' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms extraction_holds
/--
info: 'Tests.ProfileContract.avx2_family_holds' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms avx2_family_holds
/--
info: 'Tests.ProfileContract.baseline_rejected' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms baseline_rejected
/-- info: 'Tests.ProfileContract.profiles_valid' does not depend on any axioms -/
#guard_msgs in #print axioms profiles_valid
/--
info: 'Tests.ProfileContract.outcome_holds' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms outcome_holds
/--
info: 'Tests.ProfileContract.throw_holds' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms throw_holds
/--
info: 'Tests.ProfileContract.throw_transported' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms throw_transported
/--
info: 'Tests.ProfileContract.statics_transported' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms statics_transported
/--
info: 'Tests.ProfileContract.baseline_disagrees' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms baseline_disagrees
/--
info: 'Tests.ProfileContract.intrinsic_agrees' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms intrinsic_agrees
/--
info: 'Tests.ProfileContract.intrinsic_check_rejects' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms intrinsic_check_rejects
/--
info: 'Tests.ProfileContract.intrinsic_disagrees' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms intrinsic_disagrees

/-- `cil_profile_agreement` derives `ProfileAgreement` by kernel reduction. -/
theorem intrinsic_agrees_tactic : intrinsicProgram.ProfileAgreement avx512Profile
    { avx512Profile with vector256Accelerated := false } := by
  cil_profile_agreement

/-- `MethodContract.Holds.reprofile_decided` transports a contract in one line via
    `decide +kernel`. -/
theorem avx512_reprofile_decided : avx2Contract.Holds (reprofile program avx512Profile) 0 :=
  avx2_holds.reprofile_decided avx2Profile avx512Profile

/-- A leaf helper transfers to another program at a different index by body equality alone. -/
theorem leaf_body_reused (other : CIL.Method) :
    avx2Contract.Holds [other, program[0]'(by decide)] 1 :=
  avx2_holds.of_leaf_body (sourceIndex := 0) (targetIndex := 1) rfl rfl rfl

/-- Local link hypotheses are found by stepping without naming method indices. -/
theorem index_independent_local_link (body : CIL.Method) (memory : CIL.Safety.Memory)
    (frame : Frame) (callee : Nat)
    (codeAt0 : body.code[0]? = some (.call (Tests.supportedGetter "X86.Avx2")))
    (linkAt0 : body.linkAt 0 = some (.direct callee))
    (calleeHolds : avx2Contract.Holds [body] callee)
    (codeAt1 : body.code[1]? = some .ret)
    (retFlag : body.returnsValue = true)
    (noNarrow : body.returnNarrow = none) :
    WP (Execution (fun fuel => run [body] fuel 0 0 [] frame [] memory))
      (fun (_, values) => values = [.scalar (.i32 1)]) := by
  have found : ([body] : CIL.Program)[0]? = some body := rfl
  cil_contract_steps [found, codeAt0, codeAt1, retFlag, noNarrow, calleeHolds, avx2Contract]
  rfl

#print axioms intrinsic_agrees_tactic
#print axioms avx512_reprofile_decided
#print axioms leaf_body_reused
#print axioms index_independent_local_link

end Tests.ProfileContract
