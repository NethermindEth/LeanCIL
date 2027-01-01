import CIL.Safety.ExecutionInvariants

/-!
# Runtime types agree with a class catalog throughout a run

Memory a caller passes may record any runtime type.
Telling instances of two classes apart (`CIL/Safety/ClassCatalog.lean`) needs agreeing lineages.
Every object's lineage must agree with the class chains the extraction declares.
That agreement is `Memory.ClassesConsistent catalog memory`.
The caller establishes it once, at entry.
The program keeps it when each of its `newobj` and class `newarr` sites creates an agreeing type.
`System.String`, which string constructors create, and the exceptions the runtime makes for faulting
instructions must agree as well (`ObjectSitesConsistent`).
That property of the catalog, the program text and link tables alone is checked by `decide`.
Under that premise, `step_preserves_classes` up to `invoke_preserves_classes` keep the agreement.
It holds through every step, nested call, handler entry and frame exit, following `StepEffect` and
`HandlerEffect`. No other instruction creates an instance.
-/

namespace CIL.Safety

/-- A runtime type agrees with a catalog: every cataloged class in its lineage brings that
    class's own lineage as the lineage's tail. -/
def RuntimeType.ConsistentWith (catalog : List RuntimeType) (type : RuntimeType) : Prop :=
  ∀ known ∈ catalog, known.identity ∈ type.lineage → known.lineage <:+ type.lineage

instance (catalog : List RuntimeType) (type : RuntimeType) :
    Decidable (type.ConsistentWith catalog) :=
  inferInstanceAs (Decidable (∀ known ∈ catalog, _ → _))

/-- Every object in memory has a runtime type that agrees with the catalog. Expired objects
    count too: a stale reference may still name one. -/
def Memory.ClassesConsistent (catalog : List RuntimeType) (memory : Memory) : Prop :=
  ∀ id allocation type, memory.allocations id = some allocation →
    allocation.kind = .object type → type.ConsistentWith catalog

/-- An instruction at `pc` of `body` creates no instance, or creates one whose type agrees with
    the catalog. -/
def SiteConsistent (catalog : List RuntimeType) (body : CIL.Method) (pc : Nat)
    (operation : CIL.Instruction) : Prop :=
  match objectSiteType body pc operation with
  | some type => type.ConsistentWith catalog
  | none => True

instance (catalog : List RuntimeType) (body : CIL.Method) (pc : Nat)
    (operation : CIL.Instruction) : Decidable (SiteConsistent catalog body pc operation) := by
  unfold SiteConsistent
  split <;> infer_instance

/-- The exceptions the runtime makes for faulting instructions agree with the catalog. -/
def FaultExceptionsConsistent (catalog : List RuntimeType) : Prop :=
  FaultException.overflow.type.ConsistentWith catalog ∧
  FaultException.divideByZero.type.ConsistentWith catalog ∧
  FaultException.nullReference.type.ConsistentWith catalog

instance (catalog : List RuntimeType) : Decidable (FaultExceptionsConsistent catalog) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- Strings and fault exceptions agree with the catalog, and each allocating site of `program`
    creates an agreeing type. -/
def ObjectSitesConsistent (catalog : List RuntimeType) (program : CIL.Program) : Prop :=
  stringType.ConsistentWith catalog ∧ FaultExceptionsConsistent catalog ∧
  ∀ body ∈ program, ∀ pc (inside : pc < body.code.length),
    SiteConsistent catalog body pc body.code[pc]

instance (catalog : List RuntimeType) (program : CIL.Program) :
    Decidable (ObjectSitesConsistent catalog program) :=
  inferInstanceAs
    (Decidable (_ ∧ _ ∧ ∀ body ∈ program, ∀ pc (_ : pc < body.code.length), _))

/-- A step that creates no instance keeps the catalog's agreement. -/
theorem Memory.ClassesConsistent.kept {catalog : List RuntimeType} {before after : Memory}
    (consistent : before.ClassesConsistent catalog) (kept : ObjectsKept before after) :
    after.ClassesConsistent catalog := by
  intro id allocation type present kind
  obtain ⟨earlier, found, earlierKind⟩ := kept id allocation type present kind
  exact consistent id earlier type found earlierKind

#print axioms Memory.ClassesConsistent.kept

/-- An ordinary memory instruction creates no instance. -/
theorem InstructionEffect.objectsKept {before after : Memory}
    (effect : InstructionEffect before after) : ObjectsKept before after := by
  cases effect with
  | unchanged => exact .refl _
  | write written => exact write_objectsKept written
  | snapshot written => exact writeSnapshot_objectsKept written
  | slot stored =>
    obtain ⟨-, -, rfl⟩ := storeSlot_ok stored
    exact .of_allocations rfl
  | arraySlot stored =>
    obtain ⟨-, -, -, rfl⟩ := storeArraySlot_ok stored
    exact .of_allocations rfl
  | spanField stored =>
    obtain ⟨-, rfl⟩ := storeSpanField_ok stored
    exact .of_allocations rfl

/-- Resolving a static field binds its existing storage or allocates an immutable static. -/
theorem staticReference_objectsKept {descriptor : CIL.StaticDescriptor} {before after : Memory}
    {reference : Reference}
    (success : staticReference descriptor before = .ok (after, reference)) :
    ObjectsKept before after := by
  cases cached : before.staticBindings.find? (fun binding => binding.1 == descriptor.identity) with
  | some binding =>
    obtain ⟨name, address⟩ := binding
    obtain ⟨rfl, _, _⟩ := cached_static_reference_checked _ _ _ _ _ _ cached success
    exact .refl _
  | none =>
    simp only [staticReference, cached] at success
    split at success
    · cases success
    cases allocated : allocate before
        ⟨.immutableStatic,
          ⟨descriptor.bytes.length, descriptor.alignment, []⟩, true, [descriptor.bytes.length]⟩ <;>
      simp only [allocated, checkedAt, Except.mapError, Bind.bind, Except.bind,
        Pure.pure, Except.pure] at success
    · cases success
    · cases success
      have kept := allocate_objectsKept (fun _ => StorageKind.noConfusion) allocated
      exact kept

/-- Static and ordinary memory instructions create no instance. -/
theorem StaticInstructionEffect.objectsKept {body : CIL.Method} {before after : Memory}
    (effect : StaticInstructionEffect body before after) : ObjectsKept before after := by
  cases effect with
  | ordinary effect => exact effect.objectsKept
  | reference _ success => exact staticReference_objectsKept success

/-- Dynamic stack storage is a frame home, not an instance. -/
theorem StackAllocationEffect.objectsKept {before after : Memory} {frame final : Frame}
    {reference : ManagedReference}
    (effect : StackAllocationEffect before frame reference final after) :
    ObjectsKept before after := by
  cases effect with
  | empty => exact .refl _
  | fresh allocated initialized =>
    rcases initialized with rfl | written
    · exact allocateHome_objectsKept allocated
    · exact (allocateHome_objectsKept allocated).trans (write_objectsKept written)

/-- An array is heap storage, not an instance. -/
theorem ArrayAllocationEffect.objectsKept {before after : Memory} {view : ArrayView}
    (effect : ArrayAllocationEffect before view after) : ObjectsKept before after := by
  cases effect with
  | fresh _ _ allocation =>
    have kept := allocate_objectsKept (fun _ => StorageKind.noConfusion) allocation
    exact kept

/-- Object creation keeps the catalog's agreement when the created type agrees with it. -/
theorem ObjectAllocationEffect.classesConsistent {catalog : List RuntimeType}
    {before after : Memory} {type : RuntimeType} {object : Reference}
    (effect : ObjectAllocationEffect before type object after)
    (agrees : type.ConsistentWith catalog) (consistent : before.ClassesConsistent catalog) :
    after.ClassesConsistent catalog := by
  intro id allocation created present kind
  rcases effect.objects present kind with rfl | ⟨earlier, found, earlierKind⟩
  · exact agrees
  · exact consistent id earlier created found earlierKind

/-- Every checked dispatcher effect keeps the catalog's agreement.
    That needs the executed instruction's object site and strings to agree with the catalog. -/
theorem StepEffect.classesConsistent {catalog : List RuntimeType} {body : CIL.Method}
    {pc : Nat} {operation : CIL.Instruction} {frame final : Frame} {before after : Memory}
    (effect : StepEffect body pc operation frame before final after)
    (strings : stringType.ConsistentWith catalog)
    (site : SiteConsistent catalog body pc operation)
    (consistent : before.ClassesConsistent catalog) :
    after.ClassesConsistent catalog := by
  cases effect with
  | arrayAllocation effect => exact consistent.kept effect.objectsKept
  | arrayCopy effect copied =>
    exact consistent.kept (effect.objectsKept.trans copied.objectsKept)
  | pool effect => exact consistent.kept effect.objectsKept
  | objectAllocation effect created =>
    rcases created with created | rfl
    · unfold SiteConsistent at site
      rw [created] at site
      exact effect.classesConsistent site consistent
    · exact effect.classesConsistent strings consistent
  | stackAllocation effect => exact consistent.kept effect.objectsKept
  | memory effect => exact consistent.kept effect.objectsKept
  | store _ stored => exact consistent.kept (storeLocal_objectsKept stored)
  | valueHome allocated stored =>
    exact consistent.kept ((allocateHome_objectsKept allocated).trans
      (storeValue_effect _ _ _ _ stored).objectsKept)
  | localHome allocated stored =>
    exact consistent.kept ((allocateHome_objectsKept allocated).trans
      (storeLocal_objectsKept stored))
  | holderHome allocated =>
    exact consistent.kept ((allocateHome_objectsKept allocated).trans (.of_allocations rfl))
  | resume => exact consistent
  | collection _ => exact consistent.kept (setCollection_objectsKept _ _ _)
  | collectionAllocation effect created =>
    unfold SiteConsistent at site
    rw [created] at site
    exact (effect.classesConsistent site consistent).kept (setCollection_objectsKept _ _ _)

#print axioms StepEffect.classesConsistent

theorem step_preserves_classes {catalog : List RuntimeType} (body : CIL.Method)
    (operation : CIL.Instruction) (pc : Nat) (args : List Value) (frame : Frame)
    (stack : List Value)
    (m : Memory) (action : FrameAction) (strings : stringType.ConsistentWith catalog)
    (site : SiteConsistent catalog body pc operation)
    (consistent : m.ClassesConsistent catalog)
    (h : step body operation pc args frame stack m = .ok action) :
    action.memory.ClassesConsistent catalog :=
  (step_effect _ _ _ _ _ _ _ _ h).classesConsistent strings site consistent

#print axioms step_preserves_classes

theorem programStep_preserves_classes {catalog : List RuntimeType} {program : CIL.Program}
    {method pc : Nat} {args : List Value} {frame : Frame} {stack : List Value} {m : Memory}
    {action : FrameAction} (sites : ObjectSitesConsistent catalog program)
    (consistent : m.ClassesConsistent catalog)
    (hs : ProgramStep program method pc args frame stack m action) :
    action.memory.ClassesConsistent catalog := by
  obtain ⟨body, operation, found, fetched, stepped⟩ := hs
  obtain ⟨inside, rfl⟩ := List.getElem?_eq_some_iff.mp fetched
  exact step_preserves_classes _ _ _ _ _ _ _ _ sites.1
    (sites.2.2 body (List.mem_of_getElem? found) pc inside) consistent stepped

/-- A frame exit only expires storage, so it keeps the catalog's agreement. -/
theorem leaveFrame_preserves_classes {catalog : List RuntimeType} (frame : Frame) {m : Memory}
    (consistent : m.ClassesConsistent catalog) :
    (leaveFrame frame m).ClassesConsistent catalog :=
  consistent.kept (expireAll_objectsKept frame.owned m)

/-- Entering a handler keeps the catalog's agreement when the fault exceptions agree with it. -/
theorem HandlerEffect.classesConsistent {catalog : List RuntimeType} {memory after : Memory}
    (effect : HandlerEffect memory after) (agree : FaultExceptionsConsistent catalog)
    (consistent : memory.ClassesConsistent catalog) : after.ClassesConsistent catalog := by
  cases effect with
  | unchanged => exact consistent
  | @object raised _ _ created =>
    refine created.classesConsistent ?_ consistent
    cases raised
    · exact agree.1
    · exact agree.2.1
    · exact agree.2.2

#print axioms HandlerEffect.classesConsistent

/-- Every run of a program whose object sites agree with the catalog, through caught faults,
    nested calls and frame exits, keeps agreement in the memory it ends in and in both memories
    a fault leaves. -/
theorem OutcomeTrace.classes {catalog : List RuntimeType} {program : CIL.Program}
    {fuel method pc : Nat} {args : List Value} {frame : Frame} {stack : List Value}
    {memory : Memory} {outcome : Except FaultState (Memory × List Value)}
    (sites : ObjectSitesConsistent catalog program)
    (trace : OutcomeTrace program fuel method pc args frame stack memory outcome)
    (consistent : memory.ClassesConsistent catalog) :
    OutcomeHolds (fun after => after.ClassesConsistent catalog) outcome :=
  trace.preserves (fun found fetched stepped consistent =>
    programStep_preserves_classes sites consistent ⟨_, _, found, fetched, stepped⟩)
    (fun frame _ consistent => leaveFrame_preserves_classes frame consistent)
    (fun enter consistent => consistent.kept (enterFrame_objectsKept enter))
    (fun handled consistent => handled.classesConsistent sites.2.1 consistent) consistent

#print axioms OutcomeTrace.classes

/-- A successful run of a program whose object sites agree with the catalog, including every
    nested call, caught fault and frame exit, keeps agreement from its starting memory. -/
theorem run_preserves_classes {catalog : List RuntimeType} {program : CIL.Program}
    {fuel method pc : Nat} {args : List Value} {frame : Frame} {stack : List Value}
    {m final : Memory} {values : List Value} (sites : ObjectSitesConsistent catalog program)
    (consistent : m.ClassesConsistent catalog)
    (h : run program fuel method pc args frame stack m = .ok (final, values)) :
    final.ClassesConsistent catalog := by
  exact (run_ok_trace h).classes sites consistent

#print axioms run_preserves_classes

/-- A successful invocation of a program whose object sites agree with the catalog keeps the
    agreement the caller established. -/
theorem invoke_preserves_classes {catalog : List RuntimeType} {program : CIL.Program}
    {fuel method : Nat} {args values : List Value} {m final : Memory}
    (sites : ObjectSitesConsistent catalog program) (consistent : m.ClassesConsistent catalog)
    (h : invoke program fuel method args m = .ok (final, values)) :
    final.ClassesConsistent catalog := by
  obtain ⟨_, _, _, _, _, _, setup, executed⟩ := invoke_success_setup h
  exact run_preserves_classes sites (consistent.kept (enterFrame_objectsKept setup)) executed

#print axioms invoke_preserves_classes

end CIL.Safety
