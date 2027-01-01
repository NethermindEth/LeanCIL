import CIL.Safety.FrameStaticWorld
import CIL.Safety.ExecutionFrameOwnership
import CIL.Safety.StaticLifetime

/-!
# Static data stays valid through execution

`StaticWorldValid` (static bindings and their storage, for the descriptors the program
declares) is preserved by every checked step, every successful run and invocation, and every
memory observed along a run. The descriptors come from the program's own metadata through
`programStaticDescriptors`, so consumers need no separate static-site assumption.
-/

namespace CIL.Safety

/-- Static selection comes from the actual extracted method metadata. -/
def programStaticDescriptors (program : CIL.Program) : List CIL.StaticDescriptor :=
  program.flatMap fun body => body.staticSites.map Prod.snd

theorem program_static_sites_valid (program : CIL.Program) (method : Nat) (body : CIL.Method)
    (found : program[method]? = some body) :
    StaticSitesValid (programStaticDescriptors program) body := by
  intro site member
  apply List.mem_flatMap.mpr
  refine ⟨body, List.mem_of_getElem? found, ?_⟩
  exact List.mem_map.mpr ⟨site, member, rfl⟩

/-- Creating an object leaves every immutable static as it was. -/
theorem ObjectAllocationEffect.staticWorld {descriptors : List CIL.StaticDescriptor}
    {memory result : Memory} {type : RuntimeType} {object : Reference}
    (effect : ObjectAllocationEffect memory type object result) (formed : memory.WellFormed)
    (world : StaticWorldValid descriptors memory) : StaticWorldValid descriptors result := by
  apply PreservesImmutable.world (m := memory) (result := result) ?_ descriptors world
    effect.registry
  intro identity allocation present _
  have old := (formed.allocations identity allocation present).1
  exact ⟨(effect.memoryBelow.allocations identity old).trans present,
    effect.memoryBelow.cells identity old,
    fun offset => effect.memoryBelow.permissions identity old offset false⟩
#print axioms ObjectAllocationEffect.staticWorld

/-- Entering a handler keeps the static world valid. -/
theorem HandlerEffect.staticWorld {descriptors : List CIL.StaticDescriptor}
    {memory after : Memory} (effect : HandlerEffect memory after) (formed : memory.WellFormed)
    (world : StaticWorldValid descriptors memory) : StaticWorldValid descriptors after := by
  cases effect with
  | unchanged => exact world
  | object created => exact created.staticWorld formed world
#print axioms HandlerEffect.staticWorld

/-- Entering a handler keeps the allocations its frame owns. -/
theorem HandlerEffect.frameAllocations {memory after : Memory} {activation : Nat}
    {owned : List AllocationId} (effect : HandlerEffect memory after)
    (formed : memory.WellFormed) (owns : FrameAllocations memory activation owned) :
    FrameAllocations after activation owned :=
  owns.preserve effect.allocations fun id member => by
    obtain ⟨_, present, _, _⟩ := owns id member
    exact (formed.allocations _ _ present).1
#print axioms HandlerEffect.frameAllocations

theorem step_preserves_static_world (descriptors : List CIL.StaticDescriptor)
    (body : CIL.Method) (operation : CIL.Instruction) (pc : Nat) (args : List Value)
    (frame : Frame) (stack : List Value) (m : Memory) (action : FrameAction)
    (hm : m.WellFormed) (sites : StaticSitesValid descriptors body)
    (world : StaticWorldValid descriptors m)
    (h : step body operation pc args frame stack m = .ok action) :
    StaticWorldValid descriptors action.memory := by
  have effect := step_effect _ _ _ _ _ _ _ _ h
  generalize action.frameAfter frame = final, action.memory = result at effect ⊢
  cases effect with
  | pool effect => exact (effect.immutable hm).world descriptors world effect.registry
  | arrayAllocation effect =>
    apply PreservesImmutable.world (m := m) (result := result) ?_ descriptors world effect.registry
    intro identity allocation present _
    have old := (hm.allocations identity allocation present).1
    exact ⟨(effect.below.allocations identity old).trans present, effect.below.cells identity old,
      fun offset => effect.below.permissions identity old offset false⟩
  | arrayCopy effect copied =>
    refine copied.staticWorld descriptors ?_
    apply PreservesImmutable.world (m := m) ?_ descriptors world effect.registry
    intro identity allocation present _
    have old := (hm.allocations identity allocation present).1
    exact ⟨(effect.below.allocations identity old).trans present, effect.below.cells identity old,
      fun offset => effect.below.permissions identity old offset false⟩
  | objectAllocation effect => exact effect.staticWorld hm world
  | stackAllocation effect =>
    cases effect with
    | empty => exact world
    | fresh allocated initialized =>
      have ready := allocateHome_preserves_static_world _ _ _ _ _ _ hm world allocated
      rcases initialized with rfl | written
      · exact ready
      · exact write_preserves_static_world _ _ _ _ _ _ ready written
  | memory effect => exact effect.staticWorld descriptors hm sites world
  | store _ stored => exact storeLocal_preserves_static_world _ _ _ _ _ _ world stored
  | valueHome allocated stored =>
    exact storeValue_preserves_static_world _ _ _ _ _
      (allocateHome_preserves_static_world _ _ _ _ _ _ hm world allocated) stored
  | localHome allocated stored =>
    exact storeLocal_preserves_static_world _ _ _ _ _ _
      (allocateHome_preserves_static_world _ _ _ _ _ _ hm world allocated) stored
  | @holderHome _ _ width field allocated =>
    exact ((allocateHome_setup _ _ _ _ _ .byte allocated).initStructHome width [field] true)
      |>.staticWorld descriptors hm world
  | resume => exact world
  | collection _ =>
    exact PreservesImmutable.world (setCollection_immutable _ _ _) descriptors world rfl
  | collectionAllocation effect _ =>
    exact PreservesImmutable.world (setCollection_immutable _ _ _) descriptors
      (effect.staticWorld hm world) rfl

theorem programStep_preserves_static_world {program : CIL.Program} {method pc : Nat}
    {args : List Value} {frame : Frame} {stack : List Value} {m : Memory} {action : FrameAction}
    (step : ProgramStep program method pc args frame stack m action) (hm : m.WellFormed)
    (world : StaticWorldValid (programStaticDescriptors program) m) :
    StaticWorldValid (programStaticDescriptors program) action.memory := by
  obtain ⟨body, op, found, _, success⟩ := step
  exact step_preserves_static_world _ _ _ _ _ _ _ _ _ hm
    (program_static_sites_valid _ _ _ found) world success

theorem programStep_preserves_frame_allocations {program : CIL.Program} {method pc : Nat}
    {args : List Value} {frame : Frame} {stack : List Value} {m : Memory} {action : FrameAction}
    (step : ProgramStep program method pc args frame stack m action) (hm : m.WellFormed)
    (owns : FrameAllocations m frame.activation frame.owned) :
    FrameAllocations action.memory (action.frameAfter frame).activation
      (action.frameAfter frame).owned := by
  obtain ⟨body, op, _, _, success⟩ := step
  exact step_preserves_frame_allocations _ _ _ _ _ _ _ _ hm owns success

/-- Every run from well-formed memory whose frame owns its allocations, through caught faults,
    calls and frame exits, keeps the program's static world valid in the memory it ends in and
    in both memories a fault leaves. -/
theorem OutcomeTrace.staticWorld {program : CIL.Program} {fuel method pc : Nat}
    {args : List Value} {frame : Frame} {stack : List Value} {memory : Memory}
    {outcome : Except FaultState (Memory × List Value)}
    (trace : OutcomeTrace program fuel method pc args frame stack memory outcome)
    (formed : memory.WellFormed) (owns : FrameAllocations memory frame.activation frame.owned)
    (world : StaticWorldValid (programStaticDescriptors program) memory)
    (issued : frame.activation ≤ memory.nextIdentity) :
    OutcomeHolds (StaticWorldValid (programStaticDescriptors program)) outcome := by
  induction trace with
  | exhausted | missing => exact ⟨world, leaveFrame_preserves_static_world _ _ _ owns world⟩
  | faulted _ _ _ recovered =>
    have left := leaveFrame_preserves_static_world _ _ _ owns world
    rcases recover_error_state recovered with rfl | ⟨same, unwound⟩
    · exact ⟨world, left⟩
    · exact ⟨same ▸ world, unwound ▸ left⟩
  | caught _ _ _ recovered _ ih =>
    have kept := recover_ok_frame recovered
    have entered := recover_ok_effect recovered
    exact ih (entered.wellFormed formed)
      (by rw [kept.1, kept.2.2.1]; exact entered.frameAllocations formed owns)
      (entered.staticWorld formed world)
      (by rw [kept.1]; exact Nat.le_trans issued entered.allocations.next)
  | next found fetched stepped _ ih =>
    exact ih (programStep_preserves_wellFormed _ _ _ _ _ _ _ _ formed
        ⟨_, _, found, fetched, stepped⟩ issued)
      (programStep_preserves_frame_allocations ⟨_, _, found, fetched, stepped⟩ formed owns)
      (programStep_preserves_static_world ⟨_, _, found, fetched, stepped⟩ formed world)
      (step_activation_issued stepped issued)
  | raised found fetched stepped recovered =>
    have updated := programStep_preserves_static_world ⟨_, _, found, fetched, stepped⟩ formed world
    have left := leaveFrame_preserves_static_world _ _ _
      (programStep_preserves_frame_allocations ⟨_, _, found, fetched, stepped⟩ formed owns) updated
    rcases recover_error_state recovered with rfl | ⟨same, unwound⟩
    · exact ⟨updated, left⟩
    · exact ⟨same ▸ updated, unwound ▸ left⟩
  | raiseCaught found fetched stepped recovered _ ih =>
    have kept := recover_ok_frame recovered
    have entered := recover_ok_effect recovered
    have stepFormed := programStep_preserves_wellFormed _ _ _ _ _ _ _ _ formed
      ⟨_, _, found, fetched, stepped⟩ issued
    exact ih (entered.wellFormed stepFormed)
      (by
        rw [kept.1, kept.2.2.1]
        exact entered.frameAllocations stepFormed
          (programStep_preserves_frame_allocations ⟨_, _, found, fetched, stepped⟩ formed owns))
      (entered.staticWorld stepFormed
        (programStep_preserves_static_world ⟨_, _, found, fetched, stepped⟩ formed world))
      (by
        rw [kept.1]
        exact Nat.le_trans (step_activation_issued stepped issued) entered.allocations.next)
  | callMissing found fetched stepped | callUnentered found fetched stepped
  | tailMissing found fetched stepped | tailMismatched found fetched stepped
  | constructMissing found fetched stepped | constructUnentered found fetched stepped =>
    have updated := programStep_preserves_static_world ⟨_, _, found, fetched, stepped⟩ formed world
    exact ⟨updated, leaveFrame_preserves_static_world _ _ _
      (programStep_preserves_frame_allocations ⟨_, _, found, fetched, stepped⟩ formed owns) updated⟩
  | tailUnchecked found fetched stepped | tailUnentered found fetched stepped
  | returnUnchecked found fetched stepped =>
    have left := leaveFrame_preserves_static_world _ _ _
      (programStep_preserves_frame_allocations ⟨_, _, found, fetched, stepped⟩ formed owns)
      (programStep_preserves_static_world ⟨_, _, found, fetched, stepped⟩ formed world)
    exact ⟨left, left⟩
  | returned found fetched stepped =>
    exact leaveFrame_preserves_static_world _ _ _
      (programStep_preserves_frame_allocations ⟨_, _, found, fetched, stepped⟩ formed owns)
      (programStep_preserves_static_world ⟨_, _, found, fetched, stepped⟩ formed world)
  | tailed found fetched stepped _ _ _ enter _ ih =>
    have stepFormed := programStep_preserves_wellFormed _ _ _ _ _ _ _ _ formed
      ⟨_, _, found, fetched, stepped⟩ issued
    have updated := leaveFrame_preserves_static_world _ _ _
      (programStep_preserves_frame_allocations ⟨_, _, found, fetched, stepped⟩ formed owns)
      (programStep_preserves_static_world ⟨_, _, found, fetched, stepped⟩ formed world)
    exact ih (enterFrame_preserves_wellFormed _ _ _ _ _
        (leaveFrame_preserves_wellFormed _ _ stepFormed) enter)
      (enterFrame_owned _ _ _ _ _ enter)
      (enterFrame_preserves_static_world _ _ _ _ _ _
        (leaveFrame_preserves_wellFormed _ _ stepFormed) updated enter)
      (enterFrame_issued enter)
  | called found fetched stepped _ enter childTrace _ childIH ih
  | constructed found fetched stepped _ enter childTrace _ _ childIH ih =>
    have stepFormed := programStep_preserves_wellFormed _ _ _ _ _ _ _ _ formed
      ⟨_, _, found, fetched, stepped⟩ issued
    have updated := programStep_preserves_static_world ⟨_, _, found, fetched, stepped⟩ formed world
    have childFormed := enterFrame_preserves_wellFormed _ _ _ _ _ stepFormed enter
    exact ih (childTrace.wellFormed childFormed (enterFrame_issued enter))
      (childTrace.parentFrame stepFormed
        (programStep_preserves_frame_allocations ⟨_, _, found, fetched, stepped⟩ formed owns) enter)
      (childIH childFormed (enterFrame_owned _ _ _ _ _ enter)
        (enterFrame_preserves_static_world _ _ _ _ _ _ stepFormed updated enter)
        (enterFrame_issued enter))
      (Nat.le_trans (step_activation_issued stepped issued)
        (Nat.le_trans (enterFrame_setup _ _ _ _ _ enter).fresh.1.next
          childTrace.nextIdentity_le))
  | callFaulted found fetched stepped _ enter childTrace recovered childIH
  | constructFaulted found fetched stepped _ enter childTrace recovered childIH =>
    have stepFormed := programStep_preserves_wellFormed _ _ _ _ _ _ _ _ formed
      ⟨_, _, found, fetched, stepped⟩ issued
    have updated := programStep_preserves_static_world ⟨_, _, found, fetched, stepped⟩ formed world
    have childFormed := enterFrame_preserves_wellFormed _ _ _ _ _ stepFormed enter
    have child := childIH childFormed (enterFrame_owned _ _ _ _ _ enter)
      (enterFrame_preserves_static_world _ _ _ _ _ _ stepFormed updated enter)
      (enterFrame_issued enter)
    have parent := childTrace.parentFrame stepFormed
      (programStep_preserves_frame_allocations ⟨_, _, found, fetched, stepped⟩ formed owns) enter
    have left := leaveFrame_preserves_static_world _ _ _ parent.2 child.2
    rcases recover_error_state recovered with rfl | ⟨same, unwound⟩
    · exact ⟨child.1, left⟩
    · exact ⟨same ▸ child.2, unwound ▸ left⟩
  | callCaught found fetched stepped _ enter childTrace recovered _ childIH ih
  | constructCaught found fetched stepped _ enter childTrace recovered _ childIH ih =>
    have stepFormed := programStep_preserves_wellFormed _ _ _ _ _ _ _ _ formed
      ⟨_, _, found, fetched, stepped⟩ issued
    have updated := programStep_preserves_static_world ⟨_, _, found, fetched, stepped⟩ formed world
    have childFormed := enterFrame_preserves_wellFormed _ _ _ _ _ stepFormed enter
    have parent := childTrace.parentFrame stepFormed
      (programStep_preserves_frame_allocations ⟨_, _, found, fetched, stepped⟩ formed owns) enter
    have kept := recover_ok_frame recovered
    have entered := recover_ok_effect recovered
    have unwoundFormed := (childTrace.wellFormed childFormed (enterFrame_issued enter)).2
    exact ih (entered.wellFormed unwoundFormed)
      (by rw [kept.1, kept.2.2.1]; exact entered.frameAllocations unwoundFormed parent.2)
      (entered.staticWorld unwoundFormed (childIH childFormed (enterFrame_owned _ _ _ _ _ enter)
        (enterFrame_preserves_static_world _ _ _ _ _ _ stepFormed updated enter)
        (enterFrame_issued enter)).2)
      (by
        rw [kept.1]
        exact Nat.le_trans (step_activation_issued stepped issued)
          (Nat.le_trans (enterFrame_setup _ _ _ _ _ enter).fresh.1.next
            (Nat.le_trans childTrace.nextIdentity_le.2 entered.allocations.next)))
  | constructValued found fetched stepped _ enter childTrace _ childIH
  | constructUnloaded found fetched stepped _ enter childTrace _ childIH =>
    have stepFormed := programStep_preserves_wellFormed _ _ _ _ _ _ _ _ formed
      ⟨_, _, found, fetched, stepped⟩ issued
    have updated := programStep_preserves_static_world ⟨_, _, found, fetched, stepped⟩ formed world
    have childFormed := enterFrame_preserves_wellFormed _ _ _ _ _ stepFormed enter
    have child := childIH childFormed (enterFrame_owned _ _ _ _ _ enter)
      (enterFrame_preserves_static_world _ _ _ _ _ _ stepFormed updated enter)
      (enterFrame_issued enter)
    exact ⟨child, leaveFrame_preserves_static_world _ _ _
      (childTrace.parentFrame stepFormed
        (programStep_preserves_frame_allocations ⟨_, _, found, fetched, stepped⟩ formed owns) enter)
      child⟩

#print axioms OutcomeTrace.staticWorld

theorem run_preserves_static_world (program : CIL.Program) (fuel method pc : Nat)
    (args : List Value) (frame : Frame) (stack : List Value) (m final : Memory)
    (values : List Value) (hm : m.WellFormed)
    (owns : FrameAllocations m frame.activation frame.owned)
    (world : StaticWorldValid (programStaticDescriptors program) m)
    (h : run program fuel method pc args frame stack m = .ok (final, values))
    (issued : frame.activation ≤ m.nextIdentity) :
    StaticWorldValid (programStaticDescriptors program) final := by
  exact (run_ok_trace h).staticWorld hm owns world issued

theorem invoke_preserves_static_world (program : CIL.Program) (fuel method : Nat)
    (args values : List Value) (m final : Memory) (hm : m.WellFormed)
    (world : StaticWorldValid (programStaticDescriptors program) m)
    (h : invoke program fuel method args m = .ok (final, values)) :
    StaticWorldValid (programStaticDescriptors program) final := by
  obtain ⟨_, _, _, _, _, _, setup, executed⟩ := invoke_success_setup h
  exact run_preserves_static_world _ _ _ _ _ _ _ _ _ _
    (enterFrame_preserves_wellFormed _ _ _ _ _ hm setup)
    (enterFrame_owned _ _ _ _ _ setup)
    (enterFrame_preserves_static_world _ _ _ _ _ _ hm world setup) executed
    (enterFrame_issued setup)

/-- This invariant holds at actual instruction boundaries, nested calls and
    teardown, even when a later instruction faults. -/
theorem runVisits_preserves_static_world {program : CIL.Program} {fuel method pc : Nat}
    {args : List Value} {frame : Frame} {stack : List Value} {m observed : Memory}
    (visit : RunVisits program fuel method pc args frame stack m observed) (hm : m.WellFormed)
    (owns : FrameAllocations m frame.activation frame.owned)
    (world : StaticWorldValid (programStaticDescriptors program) m)
    (issued : frame.activation ≤ m.nextIdentity) :
    StaticWorldValid (programStaticDescriptors program) observed := by
  induction visit with
  | initial => exact world
  | tailExpired step _ _ _ =>
    exact leaveFrame_preserves_static_world _ _ _
      (programStep_preserves_frame_allocations step hm owns)
      (programStep_preserves_static_world step hm world)
  | @tailChild fuel method pc args frame stack m callee arguments updated body child checked
      childFrame childMemory observed step _ _ _ _ enter _ ih =>
    have hw := leaveFrame_preserves_wellFormed frame _
      (programStep_preserves_wellFormed _ _ _ _ _ _ _ _ hm step issued)
    have updated := leaveFrame_preserves_static_world _ _ _
      (programStep_preserves_frame_allocations step hm owns)
      (programStep_preserves_static_world step hm world)
    exact ih (enterFrame_preserves_wellFormed _ _ _ _ _ hw enter)
      (enterFrame_owned _ _ _ _ _ enter)
      (enterFrame_preserves_static_world _ _ _ _ _ _ hw updated enter)
      (enterFrame_issued enter)
  | stepped step => exact programStep_preserves_static_world step hm world
  | next step _ ih =>
    exact ih (programStep_preserves_wellFormed _ _ _ _ _ _ _ _ hm step issued)
      (programStep_preserves_frame_allocations step hm owns)
      (programStep_preserves_static_world step hm world)
      (programStep_activation_issued step issued)
  | entered step _ _ enter =>
    exact enterFrame_preserves_static_world _ _ _ _ _ _
      (programStep_preserves_wellFormed _ _ _ _ _ _ _ _ hm step issued)
      (programStep_preserves_static_world step hm world) enter
  | child step _ _ enter _ ih =>
    have hw := programStep_preserves_wellFormed _ _ _ _ _ _ _ _ hm step issued
    have updated := programStep_preserves_static_world step hm world
    exact ih (enterFrame_preserves_wellFormed _ _ _ _ _ hw enter)
      (enterFrame_owned _ _ _ _ _ enter)
      (enterFrame_preserves_static_world _ _ _ _ _ _ hw updated enter)
      (enterFrame_issued enter)
  | callContinue step _ enter finish _ ih
  | constructContinue step _ enter finish _ _ ih =>
    have hw := programStep_preserves_wellFormed _ _ _ _ _ _ _ _ hm step issued
    have updated := programStep_preserves_static_world step hm world
    have ownership := programStep_preserves_frame_allocations step hm owns
    have childWF := enterFrame_preserves_wellFormed _ _ _ _ _ hw enter
    have childWorld := enterFrame_preserves_static_world _ _ _ _ _ _ hw updated enter
    exact ih (run_preserves_wellFormed _ _ _ _ _ _ _ _ _ _ childWF finish
        (enterFrame_issued enter))
      (child_run_preserves_parent_frame _ _ _ _ _ _ _ _ _ _ _ hw ownership enter finish)
      (run_preserves_static_world _ _ _ _ _ _ _ _ _ _ childWF
        (enterFrame_owned _ _ _ _ _ enter) childWorld finish (enterFrame_issued enter))
      (Nat.le_trans (programStep_activation_issued step issued)
        (Nat.le_trans (enterFrame_setup _ _ _ _ _ enter).fresh.1.next
          (run_ok_trace finish).nextIdentity_le))
  | caught _ _ _ recovered _ ih =>
    have kept := recover_ok_frame recovered
    have entered := recover_ok_effect recovered
    exact ih (entered.wellFormed hm)
      (by rw [kept.1, kept.2.2.1]; exact entered.frameAllocations hm owns)
      (entered.staticWorld hm world)
      (by rw [kept.1]; exact Nat.le_trans issued entered.allocations.next)
  | raiseCaught found fetched stepped recovered _ ih =>
    have kept := recover_ok_frame recovered
    have entered := recover_ok_effect recovered
    have stepFormed := step_preserves_wellFormed _ _ _ _ _ _ _ _ hm stepped issued
    exact ih (entered.wellFormed stepFormed)
      (by
        rw [kept.1, kept.2.2.1]
        exact entered.frameAllocations stepFormed
          (programStep_preserves_frame_allocations ⟨_, _, found, fetched, stepped⟩ hm owns))
      (entered.staticWorld stepFormed
        (programStep_preserves_static_world ⟨_, _, found, fetched, stepped⟩ hm world))
      (by
        rw [kept.1]
        exact Nat.le_trans (step_activation_issued stepped issued) entered.allocations.next)
  | callCaught found fetched stepped _ enter childTrace recovered _ ih
  | constructCaught found fetched stepped _ enter childTrace recovered _ ih =>
    have stepFormed := step_preserves_wellFormed _ _ _ _ _ _ _ _ hm stepped issued
    have updated := programStep_preserves_static_world ⟨_, _, found, fetched, stepped⟩ hm world
    have childFormed := enterFrame_preserves_wellFormed _ _ _ _ _ stepFormed enter
    have parent := childTrace.parentFrame stepFormed
      (programStep_preserves_frame_allocations ⟨_, _, found, fetched, stepped⟩ hm owns) enter
    have kept := recover_ok_frame recovered
    have entered := recover_ok_effect recovered
    have unwoundFormed := (childTrace.wellFormed childFormed (enterFrame_issued enter)).2
    have childWorld := childTrace.staticWorld childFormed (enterFrame_owned _ _ _ _ _ enter)
      (enterFrame_preserves_static_world _ _ _ _ _ _ stepFormed updated enter)
      (enterFrame_issued enter)
    exact ih (entered.wellFormed unwoundFormed)
      (by rw [kept.1, kept.2.2.1]; exact entered.frameAllocations unwoundFormed parent.2)
      (entered.staticWorld unwoundFormed childWorld.2)
      (by
        rw [kept.1]
        exact Nat.le_trans (step_activation_issued stepped issued)
          (Nat.le_trans (enterFrame_setup _ _ _ _ _ enter).fresh.1.next
            (Nat.le_trans childTrace.nextIdentity_le.2 entered.allocations.next)))
  | expired step =>
    exact leaveFrame_preserves_static_world _ _ _
      (programStep_preserves_frame_allocations step hm owns)
      (programStep_preserves_static_world step hm world)

#print axioms program_static_sites_valid
#print axioms step_preserves_static_world
#print axioms run_preserves_static_world
#print axioms invoke_preserves_static_world
#print axioms runVisits_preserves_static_world

end CIL.Safety
