import CIL.Safety.AllocationRefinement
import Tests.AllocationRenaming
import Tests.Support

/-!
# Complete executions with private dead locals

Two live numeric locals are separated by private target homes. A nested call allocates its own
homes before the caller allocates dynamic storage, resumes its retained locals and returns
or throws.
-/

namespace Tests.AllocationExecutionRenaming

open CIL.Safety

/-- Caller-owned storage grants an explicit 64-byte dynamic stack quota for each activation. -/
def initial : Memory := { AllocationRenaming.caller with stackLimit := 64 }

/-- Granting the resource quota leaves the existing caller storage well formed. -/
theorem initial_formed : initial.WellFormed where
  allocations := AllocationRenaming.caller_formed.allocations
  views := AllocationRenaming.caller_formed.views
  slots := AllocationRenaming.caller_formed.slots
  pools := AllocationRenaming.caller_formed.pools
  collections := AllocationRenaming.caller_formed.collections
  frameLabels := AllocationRenaming.caller_formed.frameLabels
#print axioms initial_formed

/-- Two retained declarations are interleaved with three private numeric homes. -/
def indices : LocalIndexMap := .skip (.keep (.skip (.keep (.skip .nil))))

/-- The source retains one initialized word32 home and one initialized by its code. -/
def sourceBody (code : List CIL.Instruction) (links : List (Nat × CIL.Link)) : CIL.Method := {
  returnsValue := true
  locals := [.i32 7, .unmodeled]
  localKinds := [.word32, .word32]
  declared := { initLocals := false }
  code, links }

/-- Initialized private word64 homes precede, separate and follow the retained word32 homes. -/
def targetBody (code : List CIL.Instruction) (links : List (Nat × CIL.Link)) : CIL.Method := {
  returnsValue := true
  locals := [.i64 17, .i32 7, .i64 23, .unmodeled, .i64 31]
  localKinds := [.word64, .word32, .word64, .word32, .word64]
  declared := { initLocals := false }
  code := code.map indices.operation, links }

/-- Retained local operands, all method metadata and exact frame declarations match. -/
theorem bodies_related (code : List CIL.Instruction) (links : List (Nat × CIL.Link)) :
    Nonempty (MethodRenaming (sourceBody code links) (targetBody code links)) := by
  refine Nonempty.intro {
    indices := indices
    metadata := {
      profile := rfl
      returnsValue := rfl
      staticSites := rfl
      returnNarrow := rfl
      arguments := fun _ => Exists.intro _ (And.intro rfl rfl)
      declared := rfl
      environment := rfl
      links := rfl
      sourceHandlers := rfl
      targetHandlers := rfl }
    declarations :=
      .skip _ _ (by simp [InitializerFits]) (.keep _ _ (.skip _ _ (by simp [InitializerFits])
        (.keep _ _ (.skip _ _ (by simp [InitializerFits]) .nil))))
    sourceReady := ?_
    targetReady := ?_
    code := rfl }
  all_goals constructor <;> first
    | rfl
    | (intro kind member
       simp only [sourceBody, targetBody, List.mem_cons, List.not_mem_nil, or_false] at member
       rcases member with rfl | rfl | rfl | rfl | rfl <;>
         refine ⟨localWidth_bounded _, ?_, ?_⟩ <;> intro _ _ equal <;> cases equal)
#print axioms bodies_related

/-- Changing a retained initializer cannot satisfy the declaration correspondence. -/
theorem changed_initializer_rejected :
    ¬ LocalDeclarations indices [.word32, .word32] [.i32 7, .unmodeled]
      [.word64, .word32, .word64, .word32, .word64]
      [.i64 17, .i32 8, .i64 23, .unmodeled, .i64 31] := by
  intro declarations
  cases declarations
  rename_i retained
  cases retained
#print axioms changed_initializer_rejected

/-- Incompatible inserted word widths cannot establish the declaration relation. -/
theorem incompatible_dead_initializer_rejected :
    ¬ LocalDeclarations (.skip .nil) [] [] [.word32] [.i64 0] := by
  intro declarations
  cases declarations with
  | skip kind initial fits rest => simp [InitializerFits] at fits
#print axioms incompatible_dead_initializer_rejected

/-- Initializer compatibility retains width, aggregate-length and unspecified-bit checks. -/
theorem invalid_dead_initializers_rejected :
    ¬ InitializerFits .byte (.i32 256) ∧
    ¬ InitializerFits (.aggregate 2) (.aggregate [0]) ∧
    ¬ InitializerFits .vector128 (.v128Low64 0) ∧
    ¬ InitializerFits (.span (2^64) false) .nullRef := by simp [InitializerFits]
#print axioms invalid_dead_initializers_rejected

/-- The child reads seven from its retained initializer after allocating its numeric homes. -/
def childCode : List CIL.Instruction := [.ldloc 0, .ret]

/-- The caller's call, at pc 2, enters the child, method 1. -/
def callerLinks : List (Nat × CIL.Link) := [(2, .direct 1)]

/-- The inserted nonzero initializer really writes the fresh private home during frame entry. -/
theorem private_initializer_readback :
    (enterFrame (targetBody childCode []) [] initial).map
      (fun result => read result.2 ⟨2, 0⟩ 8 1) = .ok (.ok (numberBytes 17 8)) := by rfl
#print axioms private_initializer_readback

/-- A returned child value is stored before later dynamic allocation changes fresh identities. -/
def allocationPrefix : List CIL.Instruction :=
  [.ldc_i4 9, .stloc 0, .call (Tests.callee 0), .stloc 1, .ldc_i4 4, .localloc, .pop]

/-- The resumed caller reads both retained homes after its child and dynamic allocation. -/
def returningCode : List CIL.Instruction := allocationPrefix ++ [.ldloc 0, .ldloc 1, .add, .ret]

/-- The exceptional fixture raises after both the nested call and dynamic allocation finish. -/
def throwingCode : List CIL.Instruction := allocationPrefix ++ [.throw (some .invalidOperation)]

/-- Both methods use the same declaration transformation and preserve their callable indices. -/
def sourceProgram (code : List CIL.Instruction) : CIL.Program :=
  [sourceBody code callerLinks, sourceBody childCode []]

/-- An independent method returns the value stored by its finally handler on normal exit. -/
def withCleanup : CIL.Method := {
  returnsValue := true
  locals := [.i32 0]
  localKinds := [.word32]
  code := [.leave 4, .ldc_i4 1, .stloc 0, .endfinally, .ldloc 0, .ret]
  handlers := [⟨0, 1, 1, 4, .finally⟩] }

/-- The target relocates the caller and child and also contains a protected method. -/
def targetProgram (code : List CIL.Instruction) : CIL.Program :=
  [targetBody code callerLinks, targetBody childCode [], withCleanup]

/-- The complete program satisfies the checked method correspondence, including its child. -/
theorem programs_related (code : List CIL.Instruction) :
    ProgramRenaming (sourceProgram code) (targetProgram code) := by
  constructor
  intro method body found
  cases method with
  | zero =>
    cases found
    exact ⟨_, rfl, bodies_related code callerLinks⟩
  | succ method =>
    cases method with
    | zero =>
      cases found
      exact ⟨_, rfl, bodies_related childCode []⟩
    | succ method => cases found
#print axioms programs_related

/-- The protected target method cannot correspond to any third source method. -/
theorem mapped_handler_rejected (code : List CIL.Instruction) (body : CIL.Method) :
    ¬ ProgramRenaming (sourceProgram code ++ [body]) (targetProgram code) := by
  intro programs
  obtain ⟨_, found, ⟨methods⟩⟩ := programs.methods 2 body rfl
  cases found
  cases methods.metadata.targetHandlers
#print axioms mapped_handler_rejected

/-- The fixture reserves enough interpreter fuel for the caller and its child. -/
def fuel : Nat := 24

/-- Calling the unmatched target method executes its finally handler before the return. -/
theorem unmatched_finally_runs :
    (invoke (targetProgram returningCode) fuel 2 [] initial).map Prod.snd =
      .ok [.scalar (.i32 1)] := by rfl
#print axioms unmatched_finally_runs

/-- The source result memory is named from its independently evaluated invocation. -/
def sourceFinal : Memory :=
  match invoke (sourceProgram returningCode) fuel 0 [] initial with
  | .ok (memory, _) => memory
  | .error _ => initial

/-- The actual source interpreter returns sixteen, rather than an assumed method summary. -/
theorem source_returns :
    invoke (sourceProgram returningCode) fuel 0 [] initial =
      .ok (sourceFinal, [.scalar (.i32 16)]) := by rfl
#print axioms source_returns

/-- Source execution leaves the existing caller byte, descriptor and authority unchanged. -/
theorem source_confined : MemoryBelow 1 initial sourceFinal := by
  constructor <;> intro identity bound
  all_goals have same : identity = 0 := by omega
  all_goals subst identity
  all_goals repeat intro
  all_goals rfl
#print axioms source_confined

/-- The actual source raises at the instruction after the nested allocation sequence. -/
theorem source_throws :
    invoke (sourceProgram throwingCode) fuel 0 [] initial =
      .error ⟨0, 7, .thrown .invalidOperation⟩ := by rfl
#print axioms source_throws

/-- The source has consumed seven fresh identities including both frame labels and
    dynamic storage. -/
theorem source_allocation_count : sourceFinal.nextIdentity = 8 := rfl
#print axioms source_allocation_count

/-- Independent target execution consumes thirteen identities, including six private dead homes. -/
theorem target_allocation_count :
    (invoke (targetProgram returningCode) fuel 0 [] initial).map
      (fun result => result.1.nextIdentity) = .ok 14 := rfl
#print axioms target_allocation_count

/-- The checked public transfer proves actual target execution and its caller-memory postcondition.
    -/
theorem transferred_return : ∃ final,
    invoke (targetProgram returningCode) fuel 0 [] initial =
      .ok (final, [.scalar (.i32 16)]) ∧ MemoryBelow 1 initial final :=
  (programs_related returningCode).invoke_confined initial_formed
    (by intro binding member; cases member) (by intro binding member; cases member)
    (values := [.i32 16]) source_returns source_confined
#print axioms transferred_return

/-- The checked public exception transfer covers a throw after nested and dynamic allocation. -/
theorem transferred_exception :
    Raises (targetProgram throwingCode) 0 [] initial (.runtime .invalidOperation) :=
  (programs_related throwingCode).raises initial_formed
    (by intro binding member; cases member) (by intro binding member; cases member)
    (by intro value member; cases member)
    ⟨fuel, _, source_throws, rfl⟩
#print axioms transferred_exception

/-- The contract returns sixteen and preserves caller memory with an unchanged empty footprint. -/
def scalarContract : MethodContract Unit CIL.W32 := {
  args := fun _ => []
  results := fun output => [.scalar (.i32 output)]
  pre := fun _ memory => memory = initial
  footprint := fun _ => []
  post := fun _ before after output => output = 16 ∧ MemoryBelow 1 before after }

/-- The source contract follows from its actual interpreter result and caller-memory proof. -/
theorem source_contract : scalarContract.Holds (sourceProgram returningCode) 0 := by
  intro input memory permitted
  change memory = initial at permitted
  subst memory
  exact ⟨fuel, (sourceFinal, [.scalar (.i32 16)]), source_returns,
    Confined.ofMemoryBelow source_confined (by decide)
      (invoke_preserves_caller_allocations _ _ _ _ _ _ _ source_returns).next,
    16, rfl, rfl, source_confined⟩
#print axioms source_contract

/-- Full Holds transfers the same contract, precondition, output encoding and empty footprint. -/
theorem transferred_contract : scalarContract.Holds (targetProgram returningCode) 0 := by
  apply source_contract.of_allocationRenaming (programs_related returningCode)
  · intro input memory permitted
    change memory = initial at permitted
    subst memory
    exact ⟨initial_formed, (by intro binding member; cases member),
      (by intro binding member; cases member)⟩
  · intro _ _ _ output _ _
    exact ⟨[.i32 output], rfl⟩
  · intro input before sourceFinal targetFinal output permitted related agree _ post
    change before = initial at permitted
    subst before
    exact ⟨post.1, agree.confined related initial_formed (Nat.le_refl _) post.2⟩
#print axioms transferred_contract

/-- The default zero resource quota still rejects the same nonzero dynamic allocation. -/
theorem zero_quota_rejected :
    invoke (sourceProgram returningCode) fuel 0 [] AllocationRenaming.caller =
      .error ⟨0, 5, .stackAllocationFailure 16 0⟩ := rfl
#print axioms zero_quota_rejected

/-- Leaving the first local operand unrelocated violates the exact instruction equation. -/
theorem unchanged_operand_rejected :
    ([.ldloc 0] : List CIL.Instruction) ≠ [.ldloc 0].map indices.operation := by
  intro equal; cases equal
#print axioms unchanged_operand_rejected

/-- Replacing the nested call's method violates the exact instruction equation. -/
theorem changed_callee_rejected :
    ([.call (Tests.callee 0)] : List CIL.Instruction) ≠
      [.call (Tests.callee 1)].map indices.operation := by
  intro equal; cases equal
#print axioms changed_callee_rejected

/-- A callee invoked from inside an entered frame transfers its scalar result. The entered memory
    holds the caller's frame label, and `invoke_scalars` takes it from `WellFormed` alone. -/
theorem invoke_scalars_after_entry {sourceProgram targetProgram : CIL.Program}
    (programs : ProgramRenaming sourceProgram targetProgram) {caller : CIL.Method}
    {callerArguments arguments : List Value} {memory entered final : Memory} {frame : Frame}
    (formed : memory.WellFormed) (statics : memory.StaticBindingsBounded)
    (literals : memory.LiteralsBounded)
    (entry : enterFrame caller callerArguments memory = .ok (frame, entered))
    {fuel method : Nat} {values : List CIL.Value}
    (success : invoke sourceProgram fuel method arguments entered =
      .ok (final, values.map Value.scalar)) :
    ∃ targetFinal, invoke targetProgram fuel method arguments entered =
      .ok (targetFinal, values.map Value.scalar) ∧
      BytesBelow entered.nextIdentity final targetFinal ∧
      SlotsAgreeBelow entered.nextIdentity final targetFinal := by
  have setup := enterFrame_setup _ _ _ _ _ entry
  exact programs.invoke_scalars (enterFrame_preserves_wellFormed _ _ _ _ _ formed entry)
    (enterFrame_staticBindingsBounded statics entry)
    (fun binding member => Nat.lt_of_lt_of_le (literals binding (setup.literals ▸ member))
      setup.fresh.1.next) success
#print axioms invoke_scalars_after_entry

end Tests.AllocationExecutionRenaming

namespace Tests.InitializedLocalControls
open CIL.Safety

/-- A compact method has no local declarations and returns a fixed scalar. -/
def compact : CIL.Method := {
  locals := [], returnsValue := true, code := [.ldc_i4 7, .ret] }

/-- The target inserts exactly one unused declaration with its supplied initializer. -/
def inserted (kind : CIL.LocalKind) (initial : CIL.Value) : CIL.Method := {
  compact with localKinds := [kind], locals := [initial] }

/-- The compact method's checked execution succeeds for arbitrary caller memory. -/
theorem compact_returns (memory : Memory) :
    invoke [compact] 3 0 [] memory = .ok (memory.enterActivation, [.scalar (.i32 7)]) := by rfl
#print axioms compact_returns

/-- A valid initializer supplies the existing ordinary-frame width requirements. -/
theorem inserted_ready (kind : CIL.LocalKind) (initial : CIL.Value)
    (fits : InitializerFits kind initial) : OrdinaryFrame (inserted kind initial) := by
  refine ⟨rfl, rfl, ?_⟩
  intro selected member
  have same : selected = kind := List.mem_singleton.mp member
  subst selected
  refine ⟨localWidth_bounded kind, ?_, ?_⟩
  · intro width writable same
    subst kind
    exact fits.1
  · intro size spans same
    subst kind
    exact fits.1
#print axioms inserted_ready

/-- The exact operand map permits any admitted initializer for the one deleted declaration. -/
theorem inserted_related (kind : CIL.LocalKind) (initial : CIL.Value)
    (fits : InitializerFits kind initial) :
    ProgramRenaming [compact] [inserted kind initial] := by
  constructor
  intro method body found
  cases method with
  | zero =>
    cases found
    refine Exists.intro (inserted kind initial) (And.intro rfl (Nonempty.intro {
      indices := .skip .nil
      metadata := {
        profile := rfl
        returnsValue := rfl
        staticSites := rfl
        returnNarrow := rfl
        arguments := fun _ => Exists.intro _ (And.intro rfl rfl)
        declared := rfl
        environment := rfl
        links := rfl
        sourceHandlers := rfl
        targetHandlers := rfl }
      declarations := .skip kind initial fits .nil
      sourceReady := ?_
      targetReady := inserted_ready kind initial fits
      code := rfl }))
    exact ⟨rfl, rfl, by intro selected member; cases member⟩
  | succ method => cases found
#print axioms inserted_related

/-- Every admitted initializer, including arbitrary zero or nonzero words, preserves the caller.
    No initializer value is observed by the constant-returning method. -/
theorem inserted_preserves_caller (kind : CIL.LocalKind) (initial : CIL.Value)
    (fits : InitializerFits kind initial)
    (memory : Memory) (formed : memory.WellFormed) (statics : memory.StaticBindingsBounded)
    (literals : memory.LiteralsBounded) :
    ∃ final, invoke [inserted kind initial] 3 0 [] memory =
      .ok (final, [.scalar (.i32 7)]) ∧ MemoryBelow memory.nextIdentity memory final := by
  exact (inserted_related kind initial fits).invoke_confined formed statics literals
    (values := [.i32 7]) (compact_returns memory) memory.enterActivation_setup.below
#print axioms inserted_preserves_caller

end Tests.InitializedLocalControls
