import CIL.Safety.StaticMemoryEquivalence
import CIL.Safety.NativeMethodTableEquivalence
import CIL.Safety.OutcomeTrace
import CIL.Safety.OperandSteps
import CIL.Safety.StackAllocationEquivalence
import CIL.Safety.ArrayPoolLemmas

/-!
# The checked interpreter respects memory equivalence

`step`, `run` and `invoke` give equivalent results on `Memory.Equivalent` memories: the same
faults, the same control flow and values, and equivalent final memory. Memory equivalence
ignores how the view list is represented, so `write_run_equivalent` lets the optimized
`write` replace the reference `writeAlwaysPrepend` without changing any checked execution.
-/

namespace CIL.Safety

/-- Reference truth tests depend only on the allocation metadata of equivalent memories. -/
theorem Memory.Equivalent.referenceNonNull {m n : Memory} (same : m.Equivalent n)
    (value : ManagedReference) : referenceNonNull m value = referenceNonNull n value := by
  simp only [CIL.Safety.referenceNonNull, same.formValue]

#print axioms Memory.Equivalent.referenceNonNull

/-- Reference equality ignores permission-list representation and byte contents. -/
theorem Memory.Equivalent.referenceEqual {m n : Memory} (same : m.Equivalent n)
    (left right : ManagedReference) : referenceEqual m left right = referenceEqual n left right := by
  simp only [CIL.Safety.referenceEqual, same.formValue, liveAllocation, same.allocations,
    same.pools]

#print axioms Memory.Equivalent.referenceEqual

/-- Equivalent memories validate the same array extents for null tests. -/
theorem Memory.Equivalent.arrayNullTest {m n : Memory} (same : m.Equivalent n)
    (present : Bool) (view : ArrayView) (other : ManagedReference) :
    arrayNullTest m present view other = arrayNullTest n present view other := by
  simp only [CIL.Safety.arrayNullTest, same.arrayValidate]

#print axioms Memory.Equivalent.arrayNullTest

/-- Object null tests depend only on the allocation table. -/
theorem Memory.Equivalent.objectNonNull {m n : Memory} (same : m.Equivalent n)
    (value : ManagedReference) : objectNonNull m value = objectNonNull n value := by
  simp only [CIL.Safety.objectNonNull, same.formObject]

/-- Object identity depends only on the allocation table. -/
theorem Memory.Equivalent.objectEqual {m n : Memory} (same : m.Equivalent n)
    (left right : ManagedReference) : objectEqual m left right = objectEqual n left right := by
  simp only [CIL.Safety.objectEqual, same.formObject]

/-- Object presence against null depends only on the allocation table. -/
theorem Memory.Equivalent.objectAboveNull {m n : Memory} (same : m.Equivalent n)
    (left right : ManagedReference) :
    objectAboveNull m left right = objectAboveNull n left right := by
  cases right <;> simp only [CIL.Safety.objectAboveNull, same.objectNonNull]

#print axioms Memory.Equivalent.objectAboveNull
#print axioms Memory.Equivalent.objectNonNull
#print axioms Memory.Equivalent.objectEqual

/-- Equivalent memories give the same unsigned pointer ordering. -/
theorem Memory.Equivalent.referenceLess {m n : Memory} (same : m.Equivalent n)
    (left right : ManagedReference) : referenceLess m left right = referenceLess n left right := by
  simp only [CIL.Safety.referenceLess, same.referencePositions]
#print axioms Memory.Equivalent.referenceLess

/-- Pointer offsets preserve allocation equivalence without inspecting byte contents. -/
theorem Memory.Equivalent.referenceSubtract {m n : Memory} (same : m.Equivalent n)
    (reference : ManagedReference) (offset : CIL.Value) :
    referenceSubtract m reference offset = referenceSubtract n reference offset := by
  simp only [CIL.Safety.referenceSubtract, displaceReference, checkedAt, same.add]
#print axioms Memory.Equivalent.referenceSubtract
theorem Memory.Equivalent.checkedValue {m n : Memory} (same : m.Equivalent n)
    (value : Value) : checkedValue m value = checkedValue n value := by
  cases value <;> simp only [CIL.Safety.checkedValue, same.formValue, same.spanValidate,
    same.arrayValidate, same.formObject]

theorem Memory.Equivalent.checkedValues {m n : Memory} (same : m.Equivalent n)
    (values : List Value) :
    values.mapM (CIL.Safety.checkedValue m) = values.mapM (CIL.Safety.checkedValue n) := by
  have equality : CIL.Safety.checkedValue m = CIL.Safety.checkedValue n := funext same.checkedValue
  rw [equality]

/-- A home reads the same view from equivalent memories, and other values are unchanged. -/
theorem Memory.Equivalent.spanView {m n : Memory} (same : m.Equivalent n) (frame : Frame)
    (value : Value) : spanView frame m value = spanView frame n value := by
  cases value <;> simp only [CIL.Safety.spanView, same.loadLocal]

/-- A call argument reads and checks the same in equivalent memories. -/
theorem Memory.Equivalent.callArgument {m n : Memory} (same : m.Equivalent n) (frame : Frame)
    (value : Value) : callArgument frame m value = callArgument frame n value := by
  simp only [CIL.Safety.callArgument, same.spanView, same.checkedValue]

/-- A call's arguments read and check the same in equivalent memories. -/
theorem Memory.Equivalent.callArguments {m n : Memory} (same : m.Equivalent n) (frame : Frame)
    (values : List Value) :
    values.mapM (CIL.Safety.callArgument frame m) =
      values.mapM (CIL.Safety.callArgument frame n) := by
  have equality : CIL.Safety.callArgument frame m = CIL.Safety.callArgument frame n :=
    funext (same.callArgument frame)
  rw [equality]

/-- A span operation's operands read the same views in equivalent memories. -/
theorem Memory.Equivalent.viewOperands {m n : Memory} (same : m.Equivalent n) (frame : Frame) :
    ∀ (count : Nat) (stack : List Value),
      viewOperands frame m count stack = viewOperands frame n count stack
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | count + 1, value :: rest => by
    simp only [CIL.Safety.viewOperands, same.spanView, same.viewOperands frame count rest]

#print axioms Memory.Equivalent.spanView
#print axioms Memory.Equivalent.callArgument
#print axioms Memory.Equivalent.callArguments
#print axioms Memory.Equivalent.viewOperands

/-- Control, values and frames agree exactly; only the representation of memory
    views may differ. -/
inductive FrameActionEquivalent : FrameAction → FrameAction → Prop where
  | next {m n : Memory} (same : m.Equivalent n) (pc stack frame) :
      FrameActionEquivalent (.next pc stack frame m) (.next pc stack frame n)
  | call {m n : Memory} (same : m.Equivalent n) (callee args rest) :
      FrameActionEquivalent (.call callee args rest m) (.call callee args rest n)
  | tailCall {m n : Memory} (same : m.Equivalent n) (callee args) :
      FrameActionEquivalent (.tailCall callee args m) (.tailCall callee args n)
  | construct {m n : Memory} (same : m.Equivalent n) (callee args rest frame temporary kind) :
      FrameActionEquivalent (.construct callee args rest frame temporary kind m)
        (.construct callee args rest frame temporary kind n)
  | returned {m n : Memory} (same : m.Equivalent n) (values) :
      FrameActionEquivalent (.returned values m) (.returned values n)
  | raise {m n : Memory} (same : m.Equivalent n) (location object frame) :
      FrameActionEquivalent (.raise location object frame m) (.raise location object frame n)

/-- Managed dispatch observes only stable identities and equivalent checked arguments. -/
theorem Memory.Equivalent.calliStep {m n : Memory} (same : m.Equivalent n)
    (signature : CIL.ManagedSignature) (tail : Bool) (link : Option CIL.Link) (frame : Frame)
    (stack : List Value) :
    ResultEquivalent FrameActionEquivalent (calliStep signature tail link frame stack m)
      (calliStep signature tail link frame stack n) := by
  unfold CIL.Safety.calliStep
  split <;> try simp only [same.callArguments]
  all_goals repeat' first
    | exact .error _
    | exact .ok (FrameActionEquivalent.next same _ _ _)
    | exact .ok (FrameActionEquivalent.call same _ _ _)
    | exact .ok (FrameActionEquivalent.tailCall same _ _)
    | (apply ResultEquivalent.bind_same; intro)
    | split
#print axioms Memory.Equivalent.calliStep

/-- Fresh array bytes and authority do not depend on the old view-list representation. -/
theorem Memory.Equivalent.allocateArray {m n : Memory} (same : m.Equivalent n)
    (element : CIL.ArrayElement) (length : Nat) :
    ResultEquivalent MemoryLastEquivalent (allocateArray m element length)
      (allocateArray n element length) := by
  unfold CIL.Safety.allocateArray
  repeat first
    | exact .error _
    | (apply ResultEquivalent.bind_same; intro)
    | (apply ResultEquivalent.bind ((same.allocate _).mapError _)
       intro left right related
       obtain ⟨identity, source⟩ := left
       obtain ⟨otherIdentity, target⟩ := right
       obtain ⟨rfl, equivalent⟩ := related
       change source.Equivalent target at equivalent
       apply ResultEquivalent.ok
       refine ⟨rfl, ?_⟩
       have initialized : Memory.Equivalent
           { source with cells := fun other offset =>
               if other == identity then ⟨0, true⟩ else source.cells other offset }
           { target with cells := fun other offset =>
               if other == identity then ⟨0, true⟩ else target.cells other offset } :=
         ⟨equivalent.allocations, by simp only [equivalent.cells], equivalent.permissions,
           equivalent.nextIdentity, equivalent.staticBindings,
               equivalent.stackLimit, equivalent.heapBudget, equivalent.slots, equivalent.literals,
               equivalent.pools, equivalent.collections⟩
       exact initialized.prependView _)
    | unfold checkedAt
    | split
#print axioms Memory.Equivalent.allocateArray

/-- Equivalent memories stay equivalent when both are given the same heap budget. -/
theorem Memory.Equivalent.withHeapBudget {m n : Memory} (same : m.Equivalent n)
    (budget : Option Nat) :
    Memory.Equivalent { m with heapBudget := budget } { n with heapBudget := budget } :=
  ⟨same.allocations, same.cells, same.permissions, same.nextIdentity, same.staticBindings,
    same.stackLimit, rfl, same.slots, same.literals, same.pools, same.collections⟩
#print axioms Memory.Equivalent.withHeapBudget

/-- Object allocation charges equal budgets and grants the same fresh zeroed storage. -/
theorem Memory.Equivalent.allocateObject {m n : Memory} (same : m.Equivalent n)
    (type : RuntimeType) (size : Nat) :
    ResultEquivalent MemoryLastEquivalent (allocateObject m type size)
      (allocateObject n type size) := by
  unfold CIL.Safety.allocateObject
  rw [same.heapBudget]
  repeat first
    | exact .error _
    | (apply ResultEquivalent.bind_same; intro)
    | (apply ResultEquivalent.bind ((same.allocate _).mapError _)
       intro left right related
       obtain ⟨identity, source⟩ := left
       obtain ⟨otherIdentity, target⟩ := right
       obtain ⟨rfl, equivalent⟩ := related
       change source.Equivalent target at equivalent
       apply ResultEquivalent.ok
       refine ⟨rfl, ?_⟩
       have initialized : Memory.Equivalent
           { source with cells := fun other offset =>
               if other == identity then ⟨0, true⟩ else source.cells other offset }
           { target with cells := fun other offset =>
               if other == identity then ⟨0, true⟩ else target.cells other offset } :=
         ⟨equivalent.allocations, by simp only [equivalent.cells], equivalent.permissions,
           equivalent.nextIdentity, equivalent.staticBindings,
               equivalent.stackLimit, equivalent.heapBudget, equivalent.slots, equivalent.literals,
               equivalent.pools, equivalent.collections⟩
       exact (initialized.prependView _).withHeapBudget _)
    | unfold checkedAt
    | split
#print axioms Memory.Equivalent.allocateObject

/-- Struct field storage allocation charges equal budgets and grants the same fresh zeroed
    storage. -/
theorem Memory.Equivalent.allocateFieldStorage {m n : Memory} (same : m.Equivalent n)
    (size : Nat) :
    ResultEquivalent MemoryLastEquivalent (allocateFieldStorage m size)
      (allocateFieldStorage n size) := by
  unfold CIL.Safety.allocateFieldStorage
  rw [same.heapBudget]
  repeat first
    | exact .error _
    | (apply ResultEquivalent.bind_same; intro)
    | (apply ResultEquivalent.bind ((same.allocate _).mapError _)
       intro left right related
       obtain ⟨identity, source⟩ := left
       obtain ⟨otherIdentity, target⟩ := right
       obtain ⟨rfl, equivalent⟩ := related
       change source.Equivalent target at equivalent
       apply ResultEquivalent.ok
       refine ⟨rfl, ?_⟩
       have initialized : Memory.Equivalent
           { source with cells := fun other offset =>
               if other == identity then ⟨0, true⟩ else source.cells other offset }
           { target with cells := fun other offset =>
               if other == identity then ⟨0, true⟩ else target.cells other offset } :=
         ⟨equivalent.allocations, by simp only [equivalent.cells], equivalent.permissions,
           equivalent.nextIdentity, equivalent.staticBindings,
               equivalent.stackLimit, equivalent.heapBudget, equivalent.slots, equivalent.literals,
               equivalent.pools, equivalent.collections⟩
       exact (initialized.prependView _).withHeapBudget _)
    | unfold checkedAt
    | split
#print axioms Memory.Equivalent.allocateFieldStorage

/-- Equivalent memories give the struct-typed fields of an instance equivalent storage. -/
theorem Memory.Equivalent.allocateStructFields {m n : Memory} (same : m.Equivalent n)
    (object : Reference) (fields : List (Nat × Nat)) :
    ResultEquivalent Memory.Equivalent (allocateStructFields object fields m)
      (allocateStructFields object fields n) := by
  induction fields generalizing m n with
  | nil =>
    simp only [CIL.Safety.allocateStructFields]
    exact .ok same
  | cons field rest ih =>
    obtain ⟨index, size⟩ := field
    simp only [CIL.Safety.allocateStructFields]
    apply ResultEquivalent.bind (same.allocateFieldStorage size)
    intro left right related
    obtain ⟨storage, memory⟩ := left
    obtain ⟨otherStorage, otherMemory⟩ := right
    obtain ⟨rfl, equivalent⟩ := related
    first
      | exact ih (equivalent.setSlot _ _)
      | exact ih _ _ (equivalent.setSlot _ _)
#print axioms Memory.Equivalent.allocateStructFields

/-- Array length decoding and allocation preserve exact outcomes over equivalent memories. -/
theorem Memory.Equivalent.newArray {m n : Memory} (same : m.Equivalent n)
    (element : CIL.ArrayElement) (length : CIL.Value) :
    ResultEquivalent MemoryLastEquivalent (newArray m element length)
      (newArray n element length) := by
  cases length <;> simp only [CIL.Safety.newArray, Bind.bind, Except.bind, Pure.pure, Except.pure]
  all_goals repeat first
    | exact .error _
    | exact same.allocateArray _ _
    | split
#print axioms Memory.Equivalent.newArray

/-- Throwing a live exception depends on its allocation metadata. -/
theorem Memory.Equivalent.throwFault {m n : Memory} (same : m.Equivalent n) (stack : List Value) :
    CIL.Safety.throwFault m stack = CIL.Safety.throwFault n stack := by
  cases stack with
  | nil => rfl
  | cons value rest =>
    cases value <;> try rfl
    case object ref =>
      cases ref <;>
        simp only [CIL.Safety.throwFault, runtimeTypeOf, liveAllocation, same.allocations]

#print axioms Memory.Equivalent.throwFault

/-- Virtual dispatch reads only allocation metadata, which equivalent memories share. -/
theorem Memory.Equivalent.virtualTarget {m n : Memory} (same : m.Equivalent n)
    (targets : List (CIL.Extraction.TypeExpr × Nat)) (receiver : Reference) :
    CIL.Safety.virtualTarget m targets receiver = CIL.Safety.virtualTarget n targets receiver := by
  simp only [CIL.Safety.virtualTarget, runtimeTypeOf, liveAllocation, same.allocations]
#print axioms Memory.Equivalent.virtualTarget

/-- A type test reads only allocation metadata, which equivalent memories share. -/
theorem Memory.Equivalent.objectTest {m n : Memory} (same : m.Equivalent n)
    (type : CIL.Extraction.TypeExpr) (throwing : Bool) (reference : ManagedReference) :
    CIL.Safety.objectTest m type throwing reference =
      CIL.Safety.objectTest n type throwing reference := by
  simp only [CIL.Safety.objectTest, runtimeTypeOf, liveAllocation, same.allocations,
    same.formObject]
#print axioms Memory.Equivalent.objectTest

/-- Reference array length decoding and allocation preserve exact outcomes over equivalent
    memories. -/
theorem Memory.Equivalent.newReferenceArray {m n : Memory} (same : m.Equivalent n)
    (element : CIL.Extraction.TypeExpr) (length : CIL.Value) :
    ResultEquivalent MemoryLastEquivalent (newReferenceArray m element length)
      (newReferenceArray n element length) := by
  cases length <;> simp only [CIL.Safety.newReferenceArray, Bind.bind, Except.bind, Pure.pure,
    Except.pure]
  all_goals repeat first
    | exact .error _
    | exact same.allocateObject _ _
    | split
#print axioms Memory.Equivalent.newReferenceArray

/-- `newarr` of either array shape preserves exact outcomes over equivalent memories. -/
theorem Memory.Equivalent.allocateElements {m n : Memory} (same : m.Equivalent n)
    (shape : ElementShape) (length : CIL.Value) :
    ResultEquivalent MemoryLastEquivalent (allocateElements shape length m)
      (allocateElements shape length n) := by
  cases shape with
  | value element =>
    apply ResultEquivalent.bind (same.newArray element length)
    intro left right related
    obtain ⟨view, memory⟩ := left
    obtain ⟨otherView, otherMemory⟩ := right
    obtain ⟨rfl, equivalent⟩ := related
    exact .ok ⟨rfl, equivalent⟩
  | reference element =>
    apply ResultEquivalent.bind (same.newReferenceArray element length)
    intro left right related
    obtain ⟨array, memory⟩ := left
    obtain ⟨otherArray, otherMemory⟩ := right
    obtain ⟨rfl, equivalent⟩ := related
    exact .ok ⟨rfl, equivalent⟩
  | method signature => exact .error _
  | unsupported reason => exact .error _
#print axioms Memory.Equivalent.allocateElements

/-- Equivalent memories share the heap budget and agree on the fresh string outcome. -/
theorem Memory.Equivalent.newString {m n : Memory} (same : m.Equivalent n) :
    ResultEquivalent MemoryLastEquivalent (CIL.Safety.newString m)
      (CIL.Safety.newString n) := by
  unfold CIL.Safety.newString
  rw [same.heapBudget]
  cases n.heapBudget with
  | some _ => exact .error _
  | none => exact same.allocateObject _ _
#print axioms Memory.Equivalent.newString

/-- Equivalent memories load every argument alike, from its home or the incoming list. -/
theorem Memory.Equivalent.loadArgument {m n : Memory} (same : m.Equivalent n)
    (body : CIL.Method) (index : Nat) (args : List Value) (frame : Frame) :
    loadArgument body index args frame m = loadArgument body index args frame n := by
  simp only [CIL.Safety.loadArgument, same.checkedValue, same.loadLocal]
#print axioms Memory.Equivalent.loadArgument

/-- Equivalent memories store every argument into the same home, leaving equivalent memories. -/
theorem Memory.Equivalent.storeArgument {m n : Memory} (same : m.Equivalent n)
    (body : CIL.Method) (index : Nat) (value : Value) (frame : Frame) :
    ResultEquivalent MemoryLastEquivalent (storeArgument body index value frame m)
      (storeArgument body index value frame n) := by
  unfold CIL.Safety.storeArgument
  split
  · split
    · apply ResultEquivalent.bind (same.storeLocal _ _)
      intro left right related
      obtain ⟨home, memory⟩ := left
      obtain ⟨otherHome, otherMemory⟩ := right
      obtain ⟨rfl, equivalent⟩ := related
      exact .ok ⟨rfl, equivalent⟩
    · exact .error _
  · exact .error _
#print axioms Memory.Equivalent.storeArgument

/-- Equivalent memories give every argument the same address. -/
theorem Memory.Equivalent.addressArgument {m n : Memory} (same : m.Equivalent n)
    (body : CIL.Method) (index : Nat) (frame : Frame) :
    addressArgument body index frame m = addressArgument body index frame n := by
  simp only [CIL.Safety.addressArgument, same.localAddress]
#print axioms Memory.Equivalent.addressArgument

/-- Equivalent memories give an instance field load equivalent results. -/
theorem Memory.Equivalent.fieldLoad {m n : Memory} (same : m.Equivalent n) (body : CIL.Method)
    (field : CIL.Extraction.FieldRef) (stack : List Value) :
    ResultEquivalent MemoryFirstEquivalent (fieldLoad body field stack m)
      (fieldLoad body field stack n) := by
  unfold CIL.Safety.fieldLoad
  split
  all_goals first
    | exact same.classStructLoad _ _ _ _
    | exact same.classFieldLoad _ _ _ _
    | exact same.loadValueField _ _ _ _
    | exact same.loadAggregateField _ _ _
    | exact same.loadSpanFieldValue _ _ _ _
    | exact .error _
#print axioms Memory.Equivalent.fieldLoad

/-- Equivalent memories give an instance field store equivalent results. -/
theorem Memory.Equivalent.fieldStore {m n : Memory} (same : m.Equivalent n) (body : CIL.Method)
    (field : CIL.Extraction.FieldRef) (stack : List Value) :
    ResultEquivalent MemoryFirstEquivalent (fieldStore body field stack m)
      (fieldStore body field stack n) := by
  unfold CIL.Safety.fieldStore
  split
  all_goals first
    | exact same.classStructStore _ _ _ _
    | exact same.classFieldStore _ _ _ _
    | exact same.storeValueField _ _ _
    | exact same.storeAggregateField _ _ _
    | exact same.storeSpanFieldValue _ _ _ _
    | exact .error _
#print axioms Memory.Equivalent.fieldStore

/-- Equivalent memories validate the same field displacement and return the same reference. -/
theorem Memory.Equivalent.structFieldAddress {m n : Memory} (same : m.Equivalent n)
    (offset : Nat) (stack : List Value) :
    ResultEquivalent MemoryFirstEquivalent (structFieldAddress offset stack m)
      (structFieldAddress offset stack n) := by
  unfold CIL.Safety.structFieldAddress
  split
  · exact .error _
  · split <;> first
      | exact .error _
      | (rw [same.add]
         apply ResultEquivalent.bind_same
         intro address
         exact .ok ⟨same, rfl⟩)
#print axioms Memory.Equivalent.structFieldAddress

/-- Equivalent memories give an instance field address equivalent results. -/
theorem Memory.Equivalent.fieldReference {m n : Memory} (same : m.Equivalent n)
    (body : CIL.Method) (field : CIL.Extraction.FieldRef) (stack : List Value) :
    ResultEquivalent MemoryFirstEquivalent (fieldReference body field stack m)
      (fieldReference body field stack n) := by
  unfold CIL.Safety.fieldReference
  split
  all_goals first
    | exact same.structFieldAddress _ _
    | exact same.classStructAddress _ _ _ _
    | exact same.spanFieldReference _ _ _ _
    | exact .error _
#print axioms Memory.Equivalent.fieldReference

/-- Equivalent memories give a span constructor run in place equivalent results. -/
theorem Memory.Equivalent.spanInPlaceCall {m n : Memory} (same : m.Equivalent n)
    (constructor : CIL.SpanConstructor) (pc : Nat) (frame : Frame) (stack : List Value) :
    ResultEquivalent FrameActionEquivalent (spanInPlaceCall constructor pc frame stack m)
      (spanInPlaceCall constructor pc frame stack n) := by
  unfold CIL.Safety.spanInPlaceCall
  apply ResultEquivalent.bind (same.memoryInstruction _ _)
  intro left right related
  obtain ⟨memory, values⟩ := left
  obtain ⟨otherMemory, otherValues⟩ := right
  obtain ⟨equivalent, rfl⟩ := related
  dsimp only
  split
  · split
    · split
      · exact .error _
      · apply ResultEquivalent.bind (equivalent.storeLocal _ _)
        intro left right related
        obtain ⟨slot, memory⟩ := left
        obtain ⟨otherSlot, otherMemory⟩ := right
        obtain ⟨rfl, stored⟩ := related
        exact .ok (.next stored _ _ _)
    · exact .error _
  · exact .error _
#print axioms Memory.Equivalent.spanInPlaceCall

/-- Shared pool lookup depends only on the bound receiver and its allocation metadata. -/
theorem Memory.Equivalent.sharedPool {left right : Memory} (same : left.Equivalent right)
    (element : CIL.ArrayElement) : sharedPool left element = sharedPool right element := by
  simp only [CIL.Safety.sharedPool, same.pools, same.formObject]

#print axioms Memory.Equivalent.sharedPool

/-- Equivalent memories accept exactly the same pool receivers. -/
theorem Memory.Equivalent.poolReceiver {left right : Memory} (same : left.Equivalent right)
    (element : CIL.ArrayElement) (receiver : ManagedReference) :
    poolReceiver left element receiver = poolReceiver right element receiver := by
  simp only [CIL.Safety.poolReceiver, same.sharedPool]

#print axioms Memory.Equivalent.poolReceiver

/-- A runtime rent outcome observes the same prior bytes in equivalent memories. -/
theorem Memory.Equivalent.poolContents {left right : Memory} (same : left.Equivalent right)
    (element : CIL.ArrayElement) (choice : PoolRentChoice) :
    poolContents left element choice = poolContents right element choice := by
  simp only [CIL.Safety.poolContents, same.pools, liveAllocation, same.allocations, same.cells]

#print axioms Memory.Equivalent.poolContents

/-- Fresh rental contents and obligations preserve equivalence of the allocated storage. -/
theorem Memory.Equivalent.rentedMemory {left right allocatedLeft allocatedRight : Memory}
    (same : left.Equivalent right) (allocated : allocatedLeft.Equivalent allocatedRight)
    (view : ArrayView) (identity : Nat) (choice : PoolRentChoice)
    (remaining : List PoolRentChoice) (cells : Nat → Cell) :
    (rentedMemory left allocatedLeft view identity choice remaining cells).Equivalent
      (rentedMemory right allocatedRight view identity choice remaining cells) := by
  refine ⟨allocated.allocations, ?_, allocated.permissions, allocated.nextIdentity,
    allocated.staticBindings, allocated.stackLimit, allocated.heapBudget, allocated.slots,
    allocated.literals, ?_, allocated.collections⟩
  · simp only [CIL.Safety.rentedMemory, allocated.cells]
  · simp only [CIL.Safety.rentedMemory, same.pools]

#print axioms Memory.Equivalent.rentedMemory

/-- Equivalent memories revoke the same rental authority and clear the same retained bytes. -/
theorem Memory.Equivalent.returnedMemory {left right : Memory} (same : left.Equivalent right)
    (lease : PoolLease) (clear : Bool) :
    (returnedMemory left lease clear).Equivalent (returnedMemory right lease clear) := by
  refine ⟨same.allocations, ?_, ?_, same.nextIdentity, same.staticBindings, same.stackLimit,
    same.heapBudget, same.slots, same.literals, ?_, same.collections⟩
  · simp only [CIL.Safety.returnedMemory, same.cells]
  · intro writing reference
    by_cases returned : reference.allocation = lease.identity
    · cases reference
      subst_vars
      rw [returnedMemory_noAuthority, returnedMemory_noAuthority]
    · rw [returnedMemory_otherAuthority _ _ _ _ _ returned,
        returnedMemory_otherAuthority _ _ _ _ _ returned, same.permissions]
  · simp only [CIL.Safety.returnedMemory, same.pools]

#print axioms Memory.Equivalent.returnedMemory

/-- Identical runtime choices rent equivalent arrays, including their excess capacity and bytes. -/
theorem Memory.Equivalent.rentArray {left right : Memory} (same : left.Equivalent right)
    (element : CIL.ArrayElement) (receiver : ManagedReference) (minimum : BitVec 32) :
    ResultEquivalent MemoryLastEquivalent (rentArray left element receiver minimum)
      (rentArray right element receiver minimum) := by
  unfold CIL.Safety.rentArray
  -- A failing guard keeps no continuation; left in place, each guard doubles the term.
  simp only [same.poolReceiver, same.pools, same.nextIdentity, same.poolContents, error_bind_eq]
  repeat first
    | exact .error _
    | (apply ResultEquivalent.bind_same; intro)
    | (apply ResultEquivalent.bind (same.allocateArray _ _)
       intro first second related
       obtain ⟨view, allocatedLeft⟩ := first
       obtain ⟨otherView, allocatedRight⟩ := second
       obtain ⟨rfl, allocated⟩ := related
       exact .ok ⟨rfl, same.rentedMemory allocated _ _ _ _ _⟩)
    | split

#print axioms Memory.Equivalent.rentArray

/-- Return's protocol, clearing and authority effects respect memory equivalence. -/
theorem Memory.Equivalent.returnArray {left right : Memory} (same : left.Equivalent right)
    (element : CIL.ArrayElement) (receiver : ManagedReference) (view : ArrayView) (clear : Bool) :
    ResultEquivalent Memory.Equivalent (returnArray left element receiver view clear)
      (returnArray right element receiver view clear) := by
  unfold CIL.Safety.returnArray
  simp only [same.poolReceiver, same.pools, liveAllocation, same.allocations, same.access,
    error_bind_eq]
  repeat first
    | exact .error _
    | exact .ok (same.returnedMemory _ _)
    | (apply ResultEquivalent.bind_same; intro)
    | split

#print axioms Memory.Equivalent.returnArray

/-- Pool stack operations retain the same values and equivalent memory. -/
theorem Memory.Equivalent.arrayPoolInstruction {left right : Memory}
    (same : left.Equivalent right) (operation : CIL.ArrayPoolOperation)
    (element : CIL.ArrayElement) (stack : List Value) :
    ResultEquivalent MemoryFirstEquivalent (arrayPoolInstruction operation element stack left)
      (arrayPoolInstruction operation element stack right) := by
  unfold CIL.Safety.arrayPoolInstruction
  split
  · rw [same.sharedPool]
    apply ResultEquivalent.bind_same
    intro receiver
    exact .ok ⟨same, rfl⟩
  · apply ResultEquivalent.bind (same.rentArray _ _ _)
    rintro ⟨view, memory⟩ ⟨otherView, otherMemory⟩ ⟨rfl, memories⟩
    exact .ok ⟨memories, rfl⟩
  · apply ResultEquivalent.bind (same.returnArray _ _ _ _)
    intro memory otherMemory memories
    exact .ok ⟨memories, rfl⟩
  · apply ResultEquivalent.bind (same.returnArray _ _ _ _)
    intro memory otherMemory memories
    exact .ok ⟨memories, rfl⟩
  · exact .error _

#print axioms Memory.Equivalent.arrayPoolInstruction

/-- Equivalent memories stay equivalent when one instance's contents are replaced in both. -/
theorem Memory.Equivalent.setCollection {m n : Memory} (same : m.Equivalent n)
    (id : AllocationId) (state : CollectionState) :
    (CIL.Safety.setCollection m id state).Equivalent (CIL.Safety.setCollection n id state) :=
  ⟨same.allocations, same.cells, same.permissions, same.nextIdentity, same.staticBindings,
    same.stackLimit, same.heapBudget, same.slots, same.literals, same.pools,
    by
      funext other
      simp only [collections_setCollection, same.collections]⟩

#print axioms Memory.Equivalent.setCollection

/-- A list receiver reads only allocation metadata and the collection table. -/
theorem Memory.Equivalent.listItems {left right : Memory} (same : left.Equivalent right)
    (element : CIL.ArrayElement) (receiver : ManagedReference) :
    listItems left element receiver = listItems right element receiver := by
  simp only [CIL.Safety.listItems, same.formObject, same.collections]

#print axioms Memory.Equivalent.listItems

/-- List construction allocates the same instance and starts the same contents. -/
theorem Memory.Equivalent.createList {left right : Memory} (same : left.Equivalent right)
    (owner : CIL.Extraction.TypeExpr) (element : CIL.ArrayElement) :
    ResultEquivalent MemoryLastEquivalent (createList owner element left)
      (createList owner element right) := by
  unfold CIL.Safety.createList
  apply ResultEquivalent.bind (same.allocateObject _ _)
  rintro ⟨object, memory⟩ ⟨otherObject, otherMemory⟩ ⟨rfl, memories⟩
  exact .ok ⟨rfl, memories.setCollection _ _⟩

#print axioms Memory.Equivalent.createList

/-- List stack operations retain the same values and equivalent memory. -/
theorem Memory.Equivalent.listInstruction {left right : Memory}
    (same : left.Equivalent right) (operation : CIL.ListOperation)
    (owner : CIL.Extraction.TypeExpr) (element : CIL.ArrayElement) (stack : List Value) :
    ResultEquivalent MemoryFirstEquivalent (listInstruction operation owner element stack left)
      (listInstruction operation owner element stack right) := by
  unfold CIL.Safety.listInstruction
  simp only [same.listItems]
  repeat' first
    | exact .error _
    | (apply ResultEquivalent.bind (same.createList _ _)
       rintro ⟨_, _⟩ ⟨_, _⟩ ⟨rfl, memories⟩
       exact .ok ⟨memories, rfl⟩)
    | exact .ok ⟨same, rfl⟩
    | exact .ok ⟨same.setCollection _ _, rfl⟩
    | (apply ResultEquivalent.bind_same; intro)
    | split

#print axioms Memory.Equivalent.listInstruction

/-- Consuming the same stack probe answers keeps memories equivalent. -/
theorem Memory.Equivalent.probed {left right : Memory} (same : left.Equivalent right)
    (remaining : List Bool) :
    (probedMemory left remaining).Equivalent (probedMemory right remaining) :=
  { same with pools := congrArg (fun pools : PoolState => ({ pools with stackProbes := remaining } :
      PoolState)) same.pools }

#print axioms Memory.Equivalent.probed

/-- An empty array result has the same view on equivalent memories. -/
theorem Memory.Equivalent.emptyArray {m n : Memory} (same : m.Equivalent n)
    (element : CIL.ArrayElement) :
    ResultEquivalent MemoryLastEquivalent (emptyArray m element) (emptyArray n element) :=
  same.allocateArray element 0

#print axioms Memory.Equivalent.emptyArray

/-- `ToArray` reads the same bytes from equivalent memories and copies them alike. -/
theorem Memory.Equivalent.spanToArray {m n : Memory} (same : m.Equivalent n)
    (element : CIL.ArrayElement) (view : SpanView) :
    ResultEquivalent MemoryLastEquivalent (spanToArray m element view)
      (spanToArray n element view) := by
  have bytes : view.bytes m = view.bytes n := by
    unfold SpanView.bytes
    split <;> simp only [same.read]
  unfold CIL.Safety.spanToArray
  rw [same.spanValidate, bytes]
  apply ResultEquivalent.bind_same
  intro _
  split
  · exact .error _
  apply ResultEquivalent.bind_same
  intro copied
  apply ResultEquivalent.bind (same.allocateArray element view.length)
  rintro ⟨array, allocated⟩ ⟨_, otherAllocated⟩ ⟨rfl, memories⟩
  dsimp only
  split
  · exact .ok ⟨rfl, memories⟩
  split
  · exact .error _
  · apply ResultEquivalent.bind ((memories.write _ _ _).mapError _)
    intro result otherResult related
    exact .ok ⟨rfl, related⟩

#print axioms Memory.Equivalent.spanToArray

/-- The stack effect of `ToArray` keeps the same values over equivalent memories. -/
theorem Memory.Equivalent.spanToArrayInstruction {m n : Memory} (same : m.Equivalent n)
    (element : CIL.ArrayElement) (stack : List Value) :
    ResultEquivalent MemoryFirstEquivalent (spanToArrayInstruction element stack m)
      (spanToArrayInstruction element stack n) := by
  unfold CIL.Safety.spanToArrayInstruction
  split
  · apply ResultEquivalent.bind (same.spanToArray element _)
    rintro ⟨array, memory⟩ ⟨_, otherMemory⟩ ⟨rfl, memories⟩
    exact .ok ⟨memories, rfl⟩
  · exact .error _

#print axioms Memory.Equivalent.spanToArrayInstruction

/-- Limiting authority over one allocation keeps equivalent memories equivalent. -/
theorem Memory.Equivalent.limitAuthority {m n : Memory} (same : m.Equivalent n)
    (identity start length : Nat) :
    (limitAuthority m identity start length).Equivalent
      (limitAuthority n identity start length) :=
  ⟨same.allocations, same.cells, fun writing reference => by
      rw [limitAuthority_permitted, limitAuthority_permitted, same.permissions],
    same.nextIdentity, same.staticBindings, same.stackLimit, same.heapBudget, same.slots,
    same.literals, same.pools, same.collections⟩

#print axioms Memory.Equivalent.limitAuthority

/-- Equivalent memories create equivalent strings at the same identity. -/
theorem Memory.Equivalent.allocateString {m n : Memory} (same : m.Equivalent n)
    (units : List Nat) :
    ResultEquivalent MemoryLastEquivalent (allocateString m units) (allocateString n units) := by
  unfold CIL.Safety.allocateString
  apply ResultEquivalent.bind (same.allocateObject _ _)
  rintro ⟨string, memory⟩ ⟨otherString, otherMemory⟩ ⟨rfl, memories⟩
  apply ResultEquivalent.bind ((memories.write _ _ _).mapError _)
  intro written otherWritten equivalent
  exact .ok ⟨rfl, equivalent.limitAuthority _ _ _⟩

#print axioms Memory.Equivalent.allocateString

/-- Equivalent memories give `new string(char, int)` the same values and equivalent memory. -/
theorem Memory.Equivalent.stringFillInstruction {m n : Memory} (same : m.Equivalent n)
    (stack : List Value) :
    ResultEquivalent MemoryFirstEquivalent (stringFillInstruction stack m)
      (stringFillInstruction stack n) := by
  unfold CIL.Safety.stringFillInstruction
  repeat' first
    | exact .error _
    | exact same.stringLiteralInstruction _ _
    | (apply ResultEquivalent.bind (same.allocateString _)
       rintro ⟨string, memory⟩ ⟨otherString, otherMemory⟩ ⟨rfl, memories⟩
       exact .ok ⟨memories, rfl⟩)
    | split

#print axioms Memory.Equivalent.stringFillInstruction

/-- Equivalent memories give `String.Create` the same outcome.
    Both load the same literal or enter the same callback with the same arguments. -/
theorem Memory.Equivalent.callbackCall {m n : Memory} (same : m.Equivalent n)
    (method : CIL.Extraction.MethodRef) (catalog : List CIL.ManagedTarget) (tail : Bool)
    (pc : Nat) (frame : Frame) (stack : List Value) :
    ResultEquivalent FrameActionEquivalent (callbackCall method catalog tail pc frame stack m)
      (callbackCall method catalog tail pc frame stack n) := by
  unfold CIL.Safety.callbackCall CIL.Safety.stringCreateStep
  repeat' first
    | exact .error _
    | (apply ResultEquivalent.bind (same.stringLiteralInstruction _ _)
       rintro ⟨memory, values⟩ ⟨otherMemory, otherValues⟩ ⟨memories, rfl⟩
       exact .ok (.next memories _ _ _))
    | (apply ResultEquivalent.bind (same.allocateString _)
       rintro ⟨string, memory⟩ ⟨otherString, otherMemory⟩ ⟨rfl, memories⟩
       simp only [memories.callArgument]
       apply ResultEquivalent.bind_same
       intro argument
       exact .ok (.call memories _ _ _))
    | split

#print axioms Memory.Equivalent.callbackCall

/-- Equivalent memories give a call's runtime model equivalent results. -/
theorem Memory.Equivalent.modelStep {m n : Memory} (same : m.Equivalent n)
    (model : Option CIL.RuntimeModel) (body : CIL.Method) (pc : Nat) (frame : Frame)
    (stack : List Value) :
    ResultEquivalent FrameActionEquivalent (modelStep model body pc frame stack m)
      (modelStep model body pc frame stack n) := by
  unfold CIL.Safety.modelStep observedCall runModel intrinsicCall referenceCompareCall
    referenceSubtractCall featureCall typedTransferCall skipInitCall
  split
  all_goals try split
  all_goals try simp only [same.checkedValue, same.referenceEqual, same.referenceLess,
    same.referenceSubtract, same.formValue, same.viewOperands, same.spanFieldOperands]
  all_goals repeat' first
    | (apply ResultEquivalent.bind (same.arrayPoolInstruction _ _ _)
       rintro ⟨_, _⟩ ⟨_, _⟩ ⟨memories, rfl⟩
       exact .ok (.next memories _ _ _))
    | (apply ResultEquivalent.bind (same.listInstruction _ _ _ _)
       rintro ⟨_, _⟩ ⟨_, _⟩ ⟨memories, rfl⟩
       exact .ok (.next memories _ _ _))
    | (apply ResultEquivalent.bind (same.emptyArray _)
       rintro ⟨_, _⟩ ⟨_, _⟩ ⟨rfl, memories⟩
       exact .ok (.next memories _ _ _))
    | (apply ResultEquivalent.bind (same.spanToArrayInstruction _ _)
       rintro ⟨_, _⟩ ⟨_, _⟩ ⟨memories, rfl⟩
       exact .ok (.next memories _ _ _))
    | (apply ResultEquivalent.bind (same.stringFillInstruction _)
       rintro ⟨_, _⟩ ⟨_, _⟩ ⟨memories, rfl⟩
       exact .ok (.next memories _ _ _))
    | exact .error _
    | exact .ok (FrameActionEquivalent.next same _ _ _)
    | exact same.spanInPlaceCall _ _ _ _
    | (rw [same.pools]
       cases n.pools.stackProbes with
       | nil => exact .error _
       | cons _ remaining => exact .ok (.next (same.probed remaining) _ _ _))
    | (rw [← same.pools, ‹m.pools.stackProbes = _›]
       first | exact .error _ | exact .ok (FrameActionEquivalent.next (same.probed _) _ _ _))
    | (apply ResultEquivalent.bind_same; intro)
    | (apply ResultEquivalent.bind (same.memoryInstruction _ _)
       intro left right related
       obtain ⟨memory, values⟩ := left
       obtain ⟨otherMemory, otherValues⟩ := right
       obtain ⟨equivalent, rfl⟩ := related
       exact .ok (.next equivalent _ _ _))
    | (apply ResultEquivalent.bind (same.observedTransfer _ _ _)
       intro left right related
       obtain ⟨memory, values⟩ := left
       obtain ⟨otherMemory, otherValues⟩ := right
       obtain ⟨equivalent, rfl⟩ := related
       exact .ok (.next equivalent _ _ _))
    | split
#print axioms Memory.Equivalent.modelStep

/-- `leave` reads only the clauses and frame, and carries memory unchanged. -/
theorem Memory.Equivalent.leaveStep {m n : Memory} (same : m.Equivalent n) (body : CIL.Method)
    (pc target : Nat) (frame : Frame) :
    ResultEquivalent FrameActionEquivalent (leaveStep body pc target frame m)
      (leaveStep body pc target frame n) := by
  unfold CIL.Safety.leaveStep CIL.Safety.leaveFrom
  repeat' first | exact .error _ | exact .ok (FrameActionEquivalent.next same _ _ _) | split

#print axioms Memory.Equivalent.leaveStep

/-- `endfinally` reads only the clauses and frame, and carries memory unchanged. -/
theorem Memory.Equivalent.endFinallyStep {m n : Memory} (same : m.Equivalent n)
    (body : CIL.Method) (pc : Nat) (frame : Frame) :
    ResultEquivalent FrameActionEquivalent (endFinallyStep body pc frame m)
      (endFinallyStep body pc frame n) := by
  unfold CIL.Safety.endFinallyStep CIL.Safety.leaveFrom
  repeat' first
    | exact .error _
    | exact .ok (FrameActionEquivalent.next same _ _ _)
    | exact .ok (FrameActionEquivalent.raise same _ _ _)
    | split

#print axioms Memory.Equivalent.endFinallyStep

/-- Equivalent memories start the same constructor or give equivalent runtime model results. -/
theorem Memory.Equivalent.newobjStep {m n : Memory} (same : m.Equivalent n)
    (link : Option CIL.Link) (method : CIL.Extraction.MethodRef)
    (body : CIL.Method) (pc : Nat) (frame : Frame) (stack : List Value) :
    ResultEquivalent FrameActionEquivalent (newobjStep link method body pc frame stack m)
      (newobjStep link method body pc frame stack n) := by
  unfold CIL.Safety.newobjStep constructAggregate constructHolder constructObject
  dsimp only
  split <;> try simp only [same.callArguments]
  all_goals repeat' first
    | exact same.modelStep _ _ _ _ _
    | exact .error _
    | (apply ResultEquivalent.bind_same; intro)
    | (apply ResultEquivalent.bind (same.allocateObject _ _)
       intro left right related
       obtain ⟨object, memory⟩ := left
       obtain ⟨otherObject, otherMemory⟩ := right
       obtain ⟨rfl, equivalent⟩ := related
       apply ResultEquivalent.bind (equivalent.allocateStructFields _ _)
       intro left right related
       exact .ok (.call related _ _ _))
    | split
  all_goals
    apply ResultEquivalent.bind (same.allocateHome _ _ _ _)
    intro left right related
    obtain ⟨reference, memory⟩ := left
    obtain ⟨otherReference, otherMemory⟩ := right
    obtain ⟨rfl, equivalent⟩ := related
    first
      | exact .ok
          (FrameActionEquivalent.construct (equivalent.initStructHome _ _ _ _) _ _ _ _ _ _)
      | (apply ResultEquivalent.bind (equivalent.storeValue _ _)
         intro left right related
         exact .ok (.construct related _ _ _ _ _ _))
      | (apply ResultEquivalent.bind (equivalent.storeLocal _ _)
         intro left right related
         obtain ⟨slot, memory⟩ := left
         obtain ⟨otherSlot, otherMemory⟩ := right
         obtain ⟨rfl, stored⟩ := related
         exact .ok (.construct stored _ _ _ _ _ _))
#print axioms Memory.Equivalent.newobjStep

set_option hygiene false in
/-- Relates the arms of one step on the memories of `same`, each by the equivalence of what it
    calls. -/
local macro "equivalent_arms" : tactic => `(tactic| (
  try simp only [same.checkedValue, same.checkedValues, same.loadLocal, same.localAddress,
    same.loadArgument, same.addressArgument, same.callArguments, same.viewOperands,
    same.spanFieldOperands, same.referenceNonNull, same.referenceEqual, same.referenceDifference,
    same.referenceLess, same.referenceSubtract, same.objectNonNull, same.objectEqual,
    same.objectAboveNull, same.arrayNullTest, same.virtualTarget, same.objectTest, same.throwFault]
  repeat' first
    | with_reducible exact .error _
    | with_reducible exact same.calliStep _ _ _ _ _
    | with_reducible exact same.newobjStep _ _ _ _ _ _
    | with_reducible exact same.callbackCall _ _ _ _ _ _
    | with_reducible exact same.leaveStep _ _ _ _
    | with_reducible exact same.endFinallyStep _ _ _
    | (unfold returnFrom; simp only [same.checkedValues])
    | unfold localAllocation
    | unfold initializeSpanHome
    | with_reducible exact same.modelStep _ _ _ _ _
    | (with_reducible_and_instances apply ResultEquivalent.bind (same.allocateElements _ _)
       intro left right related
       obtain ⟨array, memory⟩ := left
       obtain ⟨otherArray, otherMemory⟩ := right
       obtain ⟨rfl, equivalent⟩ := related
       exact .ok (.next equivalent _ _ _))
    | (with_reducible_and_instances apply ResultEquivalent.bind (same.allocateStack _ _ _)
       intro left right related
       obtain ⟨reference, owner, allocated⟩ := left
       obtain ⟨otherReference, otherOwner, otherAllocated⟩ := right
       obtain ⟨rfl, rfl, equivalent⟩ := related
       exact .ok (.next equivalent _ _ _))
    | exact .ok (FrameActionEquivalent.next same _ _ _)
    | exact .ok (FrameActionEquivalent.call same _ _ _)
    | exact .ok (FrameActionEquivalent.tailCall same _ _)
    | exact .ok (FrameActionEquivalent.returned same _)
    | rw [same.addNativeTable]
    | (with_reducible_and_instances apply ResultEquivalent.bind_same; intro)
    | (with_reducible_and_instances apply ResultEquivalent.bind (same.storeLocal _ _)
       intro left right related
       obtain ⟨slot, memory⟩ := left
       obtain ⟨otherSlot, otherMemory⟩ := right
       obtain ⟨rfl, equivalent⟩ := related
       exact .ok (.next equivalent _ _ _))
    | (with_reducible_and_instances apply ResultEquivalent.bind (same.storeArgument _ _ _ _)
       intro left right related
       obtain ⟨frame, memory⟩ := left
       obtain ⟨otherFrame, otherMemory⟩ := right
       obtain ⟨rfl, equivalent⟩ := related
       exact .ok (.next equivalent _ _ _))
    | (with_reducible_and_instances apply ResultEquivalent.bind (same.memoryInstruction _ _)
       intro left right related
       obtain ⟨memory, values⟩ := left
       obtain ⟨otherMemory, otherValues⟩ := right
       obtain ⟨equivalent, rfl⟩ := related
       cases values with
       | nil => exact .error _
       | cons value rest =>
         apply ResultEquivalent.bind (equivalent.storeLocal _ _)
         intro left right related
         obtain ⟨slot, memory⟩ := left
         obtain ⟨otherSlot, otherMemory⟩ := right
         obtain ⟨rfl, stored⟩ := related
         exact .ok (.next stored _ _ _))
    | (with_reducible_and_instances apply ResultEquivalent.bind (same.staticInstruction _ _ _ _)
       intro left right related
       obtain ⟨memory, values⟩ := left
       obtain ⟨otherMemory, otherValues⟩ := right
       obtain ⟨equivalent, rfl⟩ := related
       exact .ok (.next equivalent _ _ _))
    | (with_reducible_and_instances apply ResultEquivalent.bind (same.staticLoad _ _)
       intro left right related
       obtain ⟨memory, value⟩ := left
       obtain ⟨otherMemory, otherValue⟩ := right
       obtain ⟨equivalent, rfl⟩ := related
       exact .ok (.next equivalent _ _ _))
    | (with_reducible_and_instances apply ResultEquivalent.bind (same.staticAddress _ _)
       intro left right related
       obtain ⟨memory, value⟩ := left
       obtain ⟨otherMemory, otherValue⟩ := right
       obtain ⟨equivalent, rfl⟩ := related
       exact .ok (.next equivalent _ _ _))
    | (with_reducible_and_instances
         apply ResultEquivalent.bind (same.referenceAddInstruction _ _ _)
       intro left right related
       obtain ⟨memory, values⟩ := left
       obtain ⟨otherMemory, otherValues⟩ := right
       obtain ⟨equivalent, rfl⟩ := related
       exact .ok (.next equivalent _ _ _))
    | (with_reducible_and_instances apply ResultEquivalent.bind (same.instruction _ _)
       intro left right related
       obtain ⟨memory, values⟩ := left
       obtain ⟨otherMemory, otherValues⟩ := right
       obtain ⟨equivalent, rfl⟩ := related
       exact .ok (.next equivalent _ _ _))
    | (first
         | with_reducible_and_instances
             apply ResultEquivalent.bind (same.stringLiteralInstruction _ _)
         | with_reducible_and_instances apply ResultEquivalent.bind (same.copyInitializedBytes _ _)
         | with_reducible_and_instances apply ResultEquivalent.bind (same.initializeBytes _ _)
         | with_reducible_and_instances apply ResultEquivalent.bind (same.transferObject _ _ _)
         | with_reducible_and_instances
             apply ResultEquivalent.bind (same.typedElementInstruction _ _ _)
       intro left right related
       obtain ⟨memory, values⟩ := left
       obtain ⟨otherMemory, otherValues⟩ := right
       obtain ⟨equivalent, rfl⟩ := related
       exact .ok (.next equivalent _ _ _))
    | (with_reducible_and_instances
         apply ResultEquivalent.bind (same.elementAddressInstruction _ _ _)
       intro left right related
       obtain ⟨memory, values⟩ := left
       obtain ⟨otherMemory, otherValues⟩ := right
       obtain ⟨equivalent, rfl⟩ := related
       exact .ok (.next equivalent _ _ _))
    | (with_reducible_and_instances apply ResultEquivalent.bind (same.fieldLoad _ _ _)
       intro left right related
       obtain ⟨memory, values⟩ := left
       obtain ⟨otherMemory, otherValues⟩ := right
       obtain ⟨equivalent, rfl⟩ := related
       exact .ok (.next equivalent _ _ _))
    | (with_reducible_and_instances apply ResultEquivalent.bind (same.fieldStore _ _ _)
       intro left right related
       obtain ⟨memory, values⟩ := left
       obtain ⟨otherMemory, otherValues⟩ := right
       obtain ⟨equivalent, rfl⟩ := related
       exact .ok (.next equivalent _ _ _))
    | (with_reducible_and_instances apply ResultEquivalent.bind (same.fieldReference _ _ _)
       intro left right related
       obtain ⟨memory, values⟩ := left
       obtain ⟨otherMemory, otherValues⟩ := right
       obtain ⟨equivalent, rfl⟩ := related
       exact .ok (.next equivalent _ _ _))
    | (with_reducible_and_instances apply ResultEquivalent.bind same.newString
       intro left right related
       obtain ⟨object, memory⟩ := left
       obtain ⟨otherObject, otherMemory⟩ := right
       obtain ⟨rfl, equivalent⟩ := related
       exact .ok (.next equivalent _ _ _))
    | split
    | (first
         | apply ResultEquivalent.bind (same.otherMemoryInstruction (.copyBlock _) _)
         | apply ResultEquivalent.bind (same.otherMemoryInstruction (.initBlock _) _)
       intro left right related
       obtain ⟨memory, values⟩ := left
       obtain ⟨otherMemory, otherValues⟩ := right
       obtain ⟨equivalent, rfl⟩ := related
       exact .ok (.next equivalent _ _ _))))

/-- The shared tail of a step runs alike on equivalent memories. -/
private theorem Memory.Equivalent.sharedTail {m n : Memory} (same : m.Equivalent n)
    (profile : CIL.FeatureProfile) (op : CIL.Instruction) (pc : Nat) (frame : Frame)
    (stack : List Value) :
    ResultEquivalent FrameActionEquivalent (Dispatch.sharedTail profile op pc frame stack m)
      (Dispatch.sharedTail profile op pc frame stack n) := by
  unfold Dispatch.sharedTail
  equivalent_arms
#print axioms Memory.Equivalent.sharedTail

set_option hygiene false in
/-- Relates a step past its operand guard, once its tests are open. -/
local macro "equivalent_tests" : tactic => `(tactic| (
  try simp only [same.checkedValue, same.checkedValues, same.loadLocal, same.localAddress,
    same.loadArgument, same.addressArgument, same.callArguments, same.viewOperands,
    same.spanFieldOperands, same.referenceNonNull, same.referenceEqual, same.referenceDifference,
    same.referenceLess, same.referenceSubtract, same.objectNonNull, same.objectEqual,
    same.objectAboveNull, same.arrayNullTest, same.virtualTarget, same.objectTest, same.throwFault]
  repeat' first
    | with_reducible exact .error _
    | with_reducible exact same.sharedTail _ _ _ _ _
    | (with_reducible_and_instances apply ResultEquivalent.bind_same; intro)
    | with_reducible_and_instances exact .ok (FrameActionEquivalent.next same _ _ _)
    | split
  all_goals equivalent_arms))

/-- One instruction on equivalent memories produces equivalent frame actions or the same fault. -/
theorem Memory.Equivalent.step {m n : Memory} (same : m.Equivalent n)
    (body : CIL.Method) (op : CIL.Instruction) (pc : Nat) (args : List Value)
    (frame : Frame) (stack : List Value) :
    ResultEquivalent FrameActionEquivalent (step body op pc args frame stack m)
      (step body op pc args frame stack n) := by
  by_cases shared : Dispatch.runsInTail op = true
  · rw [Dispatch.step_tail _ _ _ _ _ _ shared, Dispatch.step_tail _ _ _ _ _ _ shared]
    unfold Dispatch.specified
    equivalent_tests
  cases pair : Dispatch.faultingPair? op with
  | some operate =>
    rw [Dispatch.step_faultingPair _ _ _ _ _ _ pair, Dispatch.step_faultingPair _ _ _ _ _ _ pair]
    unfold Dispatch.specified Dispatch.arithmeticPair Dispatch.pushArithmetic
    equivalent_tests
  | none =>
  cases conversion : Dispatch.faultingConversion? op with
  | some convert =>
    rw [Dispatch.step_faultingConversion _ _ _ _ _ _ conversion,
      Dispatch.step_faultingConversion _ _ _ _ _ _ conversion]
    unfold Dispatch.specified Dispatch.convertedNumber Dispatch.pushArithmetic
    equivalent_tests
  | none =>
  by_cases tests : Dispatch.testsOperands op = true
  · cases op <;> first | (cases tests; done) | skip
    all_goals
      operand_tests
      try unfold referenceCompareCall
      try unfold referenceSubtractCall
      equivalent_tests
  cases op <;> first
    | exact absurd rfl shared
    | exact absurd rfl tests
    | (cases pair; done)
    | (cases conversion; done)
    | skip
  case' ldtoken operand => cases operand
  all_goals
    unfold CIL.Safety.step
    dsimp only
    try unfold observedCall
    equivalent_arms

#print axioms Memory.Equivalent.step

/-- The same fault and exception object, with equivalent memory at the fault and on exit. -/
private inductive FaultEquivalent : FaultState → FaultState → Prop where
  | same {before after left right : Memory} (current : before.Equivalent after)
      (exited : left.Equivalent right) (location : LocatedFault)
      (raised : Option RaisedException) :
      FaultEquivalent ⟨location, before, left, raised⟩ ⟨location, after, right, raised⟩

/-- Failure retains both memories until the caller has had a chance to catch the exception. -/
private inductive OutcomeEquivalent (relation : α → α → Prop) :
    Except FaultState α → Except FaultState α → Prop where
  | error {left right} (same : FaultEquivalent left right) :
      OutcomeEquivalent relation (.error left) (.error right)
  | ok {left right} (same : relation left right) :
      OutcomeEquivalent relation (.ok left) (.ok right)

/-- The handler resumes at the same pc with the same stack and pending resumptions. -/
private inductive ResumeEquivalent :
    Nat × List Value × Frame × Memory → Nat × List Value × Frame × Memory → Prop where
  | same {left right : Memory} (memory : left.Equivalent right) (pc stack frame) :
      ResumeEquivalent (pc, stack, frame, left) (pc, stack, frame, right)

/-- The object of a stack throw depends only on the live allocation. -/
private theorem Memory.Equivalent.thrownReference {left right : Memory}
    (same : left.Equivalent right) (op : CIL.Instruction) (stack : List Value) :
    thrownReference left op stack = thrownReference right op stack := by
  unfold CIL.Safety.thrownReference
  simp only [runtimeTypeOf, liveAllocation, same.allocations]
#print axioms Memory.Equivalent.thrownReference

/-- Equivalent allocation tables give each catch the same runtime type test. -/
private theorem Memory.Equivalent.handlerFor {left right : Memory}
    (same : left.Equivalent right) (raised : Option RaisedException) (pc index : Nat)
    (clauses : List CIL.ExceptionClause) :
    handlerFor left raised pc index clauses = handlerFor right raised pc index clauses := by
  have caught (type : CIL.Extraction.TypeExpr) (exception : RaisedException) :
      exception.caughtBy left type = exception.caughtBy right type := by
    cases exception <;> simp only [RaisedException.caughtBy, catchesObject, runtimeTypeOf,
      liveAllocation, same.allocations]
  induction clauses generalizing index with
  | nil => rfl
  | cons clause clauses later =>
    unfold CIL.Safety.handlerFor
    simp only [caught, later]
#print axioms Memory.Equivalent.handlerFor

/-- A catch receives the same object, including when the runtime allocates it on entry. -/
private theorem Memory.Equivalent.receive {left right : Memory}
    (same : left.Equivalent right) (raised : RaisedException) :
    ResultEquivalent MemoryLastEquivalent (raised.receive left) (raised.receive right) := by
  cases raised with
  | object => exact .ok ⟨rfl, same⟩
  | runtime exception =>
    simp only [RaisedException.receive, allocateFaultException]
    apply ResultEquivalent.bind (same.allocateObject _ _)
    rintro ⟨object, memory⟩ ⟨other, updated⟩ ⟨rfl, equivalent⟩
    exact .ok ⟨rfl, equivalent.limitAuthority _ _ _⟩
#print axioms Memory.Equivalent.receive

/-- Recovery either preserves equivalent fault states or enters matching handlers. -/
private theorem Memory.Equivalent.recover {left right : Memory} (same : left.Equivalent right)
    (method : Nat) (body : CIL.Method) (pc : Nat) (frame : Frame)
    {source target : FaultState} (states : FaultEquivalent source target) :
    OutcomeEquivalent ResumeEquivalent (recover method body pc frame left source)
      (recover method body pc frame right target) := by
  cases states with
  | same current exited location raised =>
    unfold CIL.Safety.recover
    simp only [same.handlerFor, FaultState.exceptionObject]
    repeat' first
      | exact OutcomeEquivalent.error (FaultEquivalent.same current exited _ _)
      | exact OutcomeEquivalent.error (FaultEquivalent.same same (same.leaveFrame _) _ _)
      | exact OutcomeEquivalent.ok (ResumeEquivalent.same same _ _ _)
      | (rename_i _ exception _
         have objects := same.receive exception
         generalize RaisedException.receive left exception = first at objects ⊢
         generalize RaisedException.receive right exception = second at objects ⊢
         cases objects with
         | error =>
           exact OutcomeEquivalent.error (FaultEquivalent.same same (same.leaveFrame _) _ _)
         | @ok lhs rhs related =>
           obtain ⟨object, memory⟩ := lhs
           obtain ⟨other, updated⟩ := rhs
           obtain ⟨rfl, paired⟩ := related
           exact OutcomeEquivalent.ok (ResumeEquivalent.same paired _ _ _))
      | split
#print axioms Memory.Equivalent.recover

/-- A child fault reaches both callers with matching unwound memory. -/
private theorem FaultEquivalent.recover {left right : FaultState}
    (same : FaultEquivalent left right) (method : Nat) (body : CIL.Method) (pc : Nat)
    (frame : Frame) :
    OutcomeEquivalent ResumeEquivalent
      (recover method body pc frame left.unwoundMemory (left.unwind frame))
      (recover method body pc frame right.unwoundMemory (right.unwind frame)) := by
  cases same with
  | same current exited location raised =>
    exact exited.recover _ _ _ _ (.same current (exited.leaveFrame frame) _ _)
#print axioms FaultEquivalent.recover

/-- An equivalent step or frame entry cannot turn an error into a success. -/
private theorem ResultEquivalent.failed {relation : α → β → Prop} {left : Except ε α}
    {right : Except ε β} {fault : ε} (same : ResultEquivalent relation left right)
    (failed : left = .error fault) : right = .error fault := by
  rw [failed] at same
  cases same
  rfl
#print axioms ResultEquivalent.failed

/-- A successful step or frame entry supplies a corresponding result on the other side. -/
private theorem ResultEquivalent.succeeded {relation : α → β → Prop} {left : Except ε α}
    {right : Except ε β} {value : α} (same : ResultEquivalent relation left right)
    (done : left = .ok value) : ∃ other, right = .ok other ∧ relation value other := by
  rw [done] at same
  cases same with
  | ok paired => exact ⟨_, rfl, paired⟩
#print axioms ResultEquivalent.succeeded

/-- A stopped recovery supplies an equivalent state on the other side. -/
private theorem OutcomeEquivalent.stopped {relation : α → α → Prop}
    {left right : Except FaultState α} {state : FaultState}
    (same : OutcomeEquivalent relation left right) (stopped : left = .error state) :
    ∃ other, right = .error other ∧ FaultEquivalent state other := by
  rw [stopped] at same
  cases same with
  | error states => exact ⟨_, rfl, states⟩
#print axioms OutcomeEquivalent.stopped

/-- Recovery on both sides resumes with the same handler inputs. -/
private theorem OutcomeEquivalent.resumed
    {left right : Except FaultState (Nat × List Value × Frame × Memory)}
    {pc : Nat} {stack : List Value} {frame : Frame} {memory : Memory}
    (same : OutcomeEquivalent ResumeEquivalent left right)
    (entered : left = .ok (pc, stack, frame, memory)) :
    ∃ other, right = .ok (pc, stack, frame, other) ∧ memory.Equivalent other := by
  rw [entered] at same
  cases same with
  | ok pair =>
    cases pair with
    | same memory => exact ⟨_, rfl, memory⟩
#print axioms OutcomeEquivalent.resumed

/-- The two child frames agree, even if their allocated storage has different view lists. -/
private theorem Memory.Equivalent.entered {left right : Memory} (same : left.Equivalent right)
    {body : CIL.Method} {args : List Value} {frame : Frame} {memory : Memory}
    (enter : CIL.Safety.enterFrame body args left = .ok (frame, memory)) :
    ∃ other, CIL.Safety.enterFrame body args right = .ok (frame, other) ∧
      memory.Equivalent other := by
  obtain ⟨⟨otherFrame, other⟩, found, related⟩ := (same.enterFrame _ _).succeeded enter
  obtain ⟨rfl, paired⟩ := related
  exact ⟨_, found, paired⟩
#print axioms Memory.Equivalent.entered

/-- Equivalent memories follow the same trace through catches and pending finally handlers. -/
private theorem OutcomeTrace.equivalent {program : CIL.Program} {fuel method pc : Nat}
    {args : List Value} {frame : Frame} {stack : List Value} {memory other : Memory}
    {outcome : Except FaultState (Memory × List Value)}
    (trace : OutcomeTrace program fuel method pc args frame stack memory outcome)
    (same : memory.Equivalent other) :
    ∃ result, OutcomeTrace program fuel method pc args frame stack other result ∧
      OutcomeEquivalent MemoryFirstEquivalent outcome result := by
  induction trace generalizing other with
  | exhausted => exact ⟨_, .exhausted, .error (.same same (same.leaveFrame _) _ _)⟩
  | missing absent => exact ⟨_, .missing absent, .error (.same same (same.leaveFrame _) _ _)⟩
  | faulted found fetched failed recovered =>
    have fault := (same.step _ _ _ _ _ _).failed failed
    rw [same.thrownReference] at recovered
    obtain ⟨_, stopped, pair⟩ :=
      (same.recover _ _ _ _ (.same same (same.leaveFrame _) _ _)).stopped recovered
    exact ⟨_, .faulted found fetched fault stopped, .error pair⟩
  | caught found fetched failed recovered _ ih =>
    have fault := (same.step _ _ _ _ _ _).failed failed
    rw [same.thrownReference] at recovered
    obtain ⟨_, resumed, pair⟩ :=
      (same.recover _ _ _ _ (.same same (same.leaveFrame _) _ _)).resumed recovered
    obtain ⟨_, later, result⟩ := ih pair
    exact ⟨_, .caught found fetched fault resumed later, result⟩
  | next found fetched stepped _ ih =>
    obtain ⟨_, action, related⟩ := (same.step _ _ _ _ _ _).succeeded stepped
    cases related with
    | next pair =>
      obtain ⟨_, later, result⟩ := ih pair
      exact ⟨_, .next found fetched action later, result⟩
  | raised found fetched stepped recovered =>
    obtain ⟨_, action, related⟩ := (same.step _ _ _ _ _ _).succeeded stepped
    cases related with
    | raise pair =>
      obtain ⟨_, stopped, states⟩ :=
        (pair.recover _ _ _ _ (.same pair (pair.leaveFrame _) _ _)).stopped recovered
      exact ⟨_, .raised found fetched action stopped, .error states⟩
  | raiseCaught found fetched stepped recovered _ ih =>
    obtain ⟨_, action, related⟩ := (same.step _ _ _ _ _ _).succeeded stepped
    cases related with
    | raise pair =>
      obtain ⟨_, resumed, ready⟩ :=
        (pair.recover _ _ _ _ (.same pair (pair.leaveFrame _) _ _)).resumed recovered
      obtain ⟨_, later, result⟩ := ih ready
      exact ⟨_, .raiseCaught found fetched action resumed later, result⟩
  | callMissing found fetched stepped absent =>
    obtain ⟨_, action, related⟩ := (same.step _ _ _ _ _ _).succeeded stepped
    cases related with
    | call pair =>
      exact ⟨_, .callMissing found fetched action absent,
        .error (.same pair (pair.leaveFrame _) _ _)⟩
  | callUnentered found fetched stepped lookup refused =>
    obtain ⟨_, action, related⟩ := (same.step _ _ _ _ _ _).succeeded stepped
    cases related with
    | call pair =>
      have rejected := (pair.enterFrame _ _).failed refused
      exact ⟨_, .callUnentered found fetched action lookup rejected,
        .error (.same pair (pair.leaveFrame _) _ _)⟩
  | called found fetched stepped lookup enter _ _ child ih =>
    obtain ⟨_, action, related⟩ := (same.step _ _ _ _ _ _).succeeded stepped
    cases related with
    | call pair =>
      obtain ⟨_, entered, ready⟩ := pair.entered enter
      obtain ⟨_, trace, result⟩ := child ready
      cases result with
      | @ok _ value related =>
        obtain ⟨returned, values⟩ := value
        obtain ⟨finished, rfl⟩ := related
        obtain ⟨_, later, result⟩ := ih finished
        exact ⟨_, .called found fetched action lookup entered trace later, result⟩
  | callFaulted found fetched stepped lookup enter _ recovered child =>
    obtain ⟨_, action, related⟩ := (same.step _ _ _ _ _ _).succeeded stepped
    cases related with
    | call pair =>
      obtain ⟨_, entered, ready⟩ := pair.entered enter
      obtain ⟨_, trace, result⟩ := child ready
      cases result with
      | error states =>
        obtain ⟨_, stopped, matched⟩ := (states.recover _ _ _ _).stopped recovered
        exact ⟨_, .callFaulted found fetched action lookup entered trace stopped,
          .error matched⟩
  | callCaught found fetched stepped lookup enter _ recovered _ child ih =>
    obtain ⟨_, action, related⟩ := (same.step _ _ _ _ _ _).succeeded stepped
    cases related with
    | call pair =>
      obtain ⟨_, entered, ready⟩ := pair.entered enter
      obtain ⟨_, trace, result⟩ := child ready
      cases result with
      | error states =>
        obtain ⟨_, resumed, caught⟩ := (states.recover _ _ _ _).resumed recovered
        obtain ⟨_, later, result⟩ := ih caught
        exact ⟨_, .callCaught found fetched action lookup entered trace resumed later, result⟩
  | tailMissing found fetched stepped absent =>
    obtain ⟨_, action, related⟩ := (same.step _ _ _ _ _ _).succeeded stepped
    cases related with
    | tailCall pair =>
      exact ⟨_, .tailMissing found fetched action absent,
        .error (.same pair (pair.leaveFrame _) _ _)⟩
  | tailMismatched found fetched stepped lookup mismatch =>
    obtain ⟨_, action, related⟩ := (same.step _ _ _ _ _ _).succeeded stepped
    cases related with
    | tailCall pair =>
      exact ⟨_, .tailMismatched found fetched action lookup mismatch,
        .error (.same pair (pair.leaveFrame _) _ _)⟩
  | tailUnchecked found fetched stepped lookup returns refused =>
    obtain ⟨_, action, related⟩ := (same.step _ _ _ _ _ _).succeeded stepped
    cases related with
    | tailCall pair =>
      rw [(pair.leaveFrame _).checkedValues] at refused
      exact ⟨_, .tailUnchecked found fetched action lookup returns refused,
        .error (.same (pair.leaveFrame _) (pair.leaveFrame _) _ _)⟩
  | tailUnentered found fetched stepped lookup returns check refused =>
    obtain ⟨_, action, related⟩ := (same.step _ _ _ _ _ _).succeeded stepped
    cases related with
    | tailCall pair =>
      rw [(pair.leaveFrame _).checkedValues] at check
      have rejected := ((pair.leaveFrame _).enterFrame _ _).failed refused
      exact ⟨_, .tailUnentered found fetched action lookup returns check rejected,
        .error (.same (pair.leaveFrame _) (pair.leaveFrame _) _ _)⟩
  | tailed found fetched stepped lookup returns check enter _ ih =>
    obtain ⟨_, action, related⟩ := (same.step _ _ _ _ _ _).succeeded stepped
    cases related with
    | tailCall pair =>
      rw [(pair.leaveFrame _).checkedValues] at check
      obtain ⟨_, entered, ready⟩ := (pair.leaveFrame _).entered enter
      obtain ⟨_, trace, result⟩ := ih ready
      exact ⟨_, .tailed found fetched action lookup returns check entered trace, result⟩
  | constructMissing found fetched stepped absent =>
    obtain ⟨_, action, related⟩ := (same.step _ _ _ _ _ _).succeeded stepped
    cases related with
    | construct pair =>
      exact ⟨_, .constructMissing found fetched action absent,
        .error (.same pair (pair.leaveFrame _) _ _)⟩
  | constructUnentered found fetched stepped lookup refused =>
    obtain ⟨_, action, related⟩ := (same.step _ _ _ _ _ _).succeeded stepped
    cases related with
    | construct pair =>
      have rejected := (pair.enterFrame _ _).failed refused
      exact ⟨_, .constructUnentered found fetched action lookup rejected,
        .error (.same pair (pair.leaveFrame _) _ _)⟩
  | constructFaulted found fetched stepped lookup enter _ recovered child =>
    obtain ⟨_, action, related⟩ := (same.step _ _ _ _ _ _).succeeded stepped
    cases related with
    | construct pair =>
      obtain ⟨_, entered, ready⟩ := pair.entered enter
      obtain ⟨_, trace, result⟩ := child ready
      cases result with
      | error states =>
        obtain ⟨_, stopped, matched⟩ := (states.recover _ _ _ _).stopped recovered
        exact ⟨_, .constructFaulted found fetched action lookup entered trace stopped,
          .error matched⟩
  | constructCaught found fetched stepped lookup enter _ recovered _ child ih =>
    obtain ⟨_, action, related⟩ := (same.step _ _ _ _ _ _).succeeded stepped
    cases related with
    | construct pair =>
      obtain ⟨_, entered, ready⟩ := pair.entered enter
      obtain ⟨_, trace, result⟩ := child ready
      cases result with
      | error states =>
        obtain ⟨_, resumed, caught⟩ := (states.recover _ _ _ _).resumed recovered
        obtain ⟨_, later, result⟩ := ih caught
        exact ⟨_, .constructCaught found fetched action lookup entered trace resumed later, result⟩
  | constructValued found fetched stepped lookup enter _ nonempty child =>
    obtain ⟨_, action, related⟩ := (same.step _ _ _ _ _ _).succeeded stepped
    cases related with
    | construct pair =>
      obtain ⟨_, entered, ready⟩ := pair.entered enter
      obtain ⟨_, trace, result⟩ := child ready
      cases result with
      | @ok _ value related =>
        obtain ⟨returned, values⟩ := value
        obtain ⟨finished, rfl⟩ := related
        exact ⟨_, .constructValued found fetched action lookup entered trace nonempty,
          .error (.same finished (finished.leaveFrame _) _ _)⟩
  | constructUnloaded found fetched stepped lookup enter _ refused child =>
    obtain ⟨_, action, related⟩ := (same.step _ _ _ _ _ _).succeeded stepped
    cases related with
    | construct pair =>
      obtain ⟨_, entered, ready⟩ := pair.entered enter
      obtain ⟨_, trace, result⟩ := child ready
      cases result with
      | @ok _ value related =>
        obtain ⟨returned, values⟩ := value
        obtain ⟨finished, rfl⟩ := related
        rw [finished.loadLocal] at refused
        exact ⟨_, .constructUnloaded found fetched action lookup entered trace refused,
          .error (.same finished (finished.leaveFrame _) _ _)⟩
  | constructed found fetched stepped lookup enter _ load _ child ih =>
    obtain ⟨_, action, related⟩ := (same.step _ _ _ _ _ _).succeeded stepped
    cases related with
    | construct pair =>
      obtain ⟨_, entered, ready⟩ := pair.entered enter
      obtain ⟨_, trace, result⟩ := child ready
      cases result with
      | @ok _ value related =>
        obtain ⟨returned, values⟩ := value
        obtain ⟨finished, rfl⟩ := related
        rw [finished.loadLocal] at load
        obtain ⟨_, later, outcome⟩ := ih finished
        exact ⟨_, .constructed found fetched action lookup entered trace load later, outcome⟩
  | returnUnchecked found fetched stepped refused =>
    obtain ⟨_, action, related⟩ := (same.step _ _ _ _ _ _).succeeded stepped
    cases related with
    | returned pair =>
      rw [(pair.leaveFrame _).checkedValues] at refused
      exact ⟨_, .returnUnchecked found fetched action refused,
        .error (.same (pair.leaveFrame _) (pair.leaveFrame _) _ _)⟩
  | returned found fetched stepped checked =>
    obtain ⟨_, action, related⟩ := (same.step _ _ _ _ _ _).succeeded stepped
    cases related with
    | returned pair =>
      rw [(pair.leaveFrame _).checkedValues] at checked
      exact ⟨_, .returned found fetched action checked, .ok ⟨pair.leaveFrame _, rfl⟩⟩
#print axioms OutcomeTrace.equivalent

/-- Equivalent initial memories have identical faults or values and equivalent final memory. -/
theorem Memory.Equivalent.run {m n : Memory} (same : m.Equivalent n)
    (program : CIL.Program) (fuel method pc : Nat) (args : List Value)
    (frame : Frame) (stack : List Value) :
    ResultEquivalent MemoryFirstEquivalent (run program fuel method pc args frame stack m)
      (run program fuel method pc args frame stack n) := by
  have trace := runFaulting_trace program fuel method pc args frame stack m
  obtain ⟨_, other, results⟩ := trace.equivalent same
  simp only [CIL.Safety.run, runWith, other.runFaulting_eq]
  generalize runFaulting _ _ _ _ _ _ _ _ = outcome at results ⊢
  cases results with
  | ok pair => exact .ok pair
  | error pair => cases pair <;> exact .error _
#print axioms Memory.Equivalent.run

/-- Equivalent memories give an invocation the same values or the same located fault. -/
theorem Memory.Equivalent.invoke {m n : Memory} (same : m.Equivalent n)
    (program : CIL.Program) (fuel method : Nat) (args : List Value) :
    ResultEquivalent MemoryFirstEquivalent (invoke program fuel method args m)
      (invoke program fuel method args n) := by
  rw [CIL.Safety.invoke_eq, CIL.Safety.invoke_eq]
  split <;> try exact .error _
  simp only [same.checkedValues]
  apply ResultEquivalent.bind_same
  intro values
  apply ResultEquivalent.bind ((same.enterFrame _ _).mapError _)
  intro left right related
  obtain ⟨frame, memory⟩ := left
  obtain ⟨otherFrame, otherMemory⟩ := right
  obtain ⟨rfl, entered⟩ := related
  exact entered.run _ _ _ _ _ _ _
#print axioms Memory.Equivalent.invoke

/-- Replacing the reference `writeAlwaysPrepend` by `write` preserves every subsequent
    checked execution, including recovery, the exact located failure and returned values. -/
theorem write_run_equivalent (memory : Memory) (reference : Reference)
    (bytes : List (BitVec 8)) (alignment : Nat) (locate : Fault → LocatedFault)
    (program : CIL.Program) (fuel method pc : Nat) (args : List Value)
    (frame : Frame) (stack : List Value) :
    ResultEquivalent MemoryFirstEquivalent
      (((write memory reference bytes alignment).mapError locate).bind fun updated =>
        run program fuel method pc args frame stack updated)
      (((writeAlwaysPrepend memory reference bytes alignment).mapError locate).bind fun updated =>
        run program fuel method pc args frame stack updated) := by
  apply ResultEquivalent.bind
    ((write_equivalent_alwaysPrepend memory reference bytes alignment).mapError locate)
  intro left right same
  exact same.run program fuel method pc args frame stack

#print axioms write_run_equivalent
#print axioms Memory.Equivalent.checkedValues

end CIL.Safety
