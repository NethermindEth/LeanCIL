import Extracted
import CIL.MethodIdentity
import CIL.Safety.SymbolicExecution
import CIL.Safety.HeapObjectFacts
import CIL.Safety.LiteralBindings
import CIL.Safety.MethodContract
import CIL.Safety.ObjectFraming
import CIL.Safety.ObjectFields
import CIL.Safety.ClassCatalog
import CIL.Safety.LoopScaffold
import CIL.Safety.Forwarders

/-!
# Returning an item to an object pool

`ItemPool.Return(item)` pushes a rented item onto the pool's intrusive free list and clears its
payload. It throws `ArgumentNullException` for a null item, `ArgumentException` for an item of
another pool and `InvalidOperationException` for an item that is already idle. The last two
exceptions run their CoreLib constructors. The null guard keeps its runtime model.
-/

open CIL.Safety
open CIL (W32)
open Extracted.Classes
namespace ExampleProof

bind_method giveBack giveBackBody :=
  "System.Void Examples.ItemPool::Return(Examples.PooledItem)"

/-- The parameter name that `Return` passes to the null guard and to `ArgumentException`. -/
abbrev parameterName : String := ldstrOperand Extracted.method0_instruction1

/-- The message for an item of another pool. -/
abbrev foreignMessage : String := ldstrOperand Extracted.method0_instruction7

/-- The message for an item that is already idle. -/
abbrev idleMessage : String := ldstrOperand Extracted.method0_instruction14

/-- `text` is a loaded literal, bound to the live object at `reference`. -/
structure Loaded (memory : Memory) (text : String) (reference : Reference) : Prop where
  bound : memory.literals.lookup text = some reference
  live : LiveObject memory reference

/-- Entering nested calls preserves every location owned by their caller. -/
private theorem enteredCalls (footprint : List (Reference × Nat)) (memory : Memory) (count : Nat) :
    Confined footprint memory (Nat.repeat Memory.enterActivation count memory) := by
  induction count with
  | zero => exact Confined.refl _ _
  | succ count kept => exact kept.trans (Confined.enterActivation _ _)

#print axioms enteredCalls

/-- A null item throws `ArgumentNullException` at the guard, pc 2, whatever pool receives it. -/
theorem return_null_item_throws (memory : Memory) (pool : ManagedReference) (name : Reference)
    (receiver : formObject memory pool = .ok (.object pool))
    (loaded : Loaded memory parameterName name) :
    ∃ fuel, invoke Extracted.program fuel giveBack [.object pool, .object .null] memory =
      .error ⟨giveBack, 2, .thrown .argumentNull⟩ := by
  have loadName := literalObject_of_lookup (memory := memory.enterActivation) loaded.bound
  cil_checked_steps [receiver, loadName, loaded.live.formed]

#print axioms return_null_item_throws

/-- The defining assembly of the CoreLib constructors `Return` runs, as decoded code names it. -/
abbrev coreLibrary : String :=
  "System.Private.CoreLib, Version=11.0.0.0, Culture=neutral, PublicKeyToken=7cec85d7bea7798e"

/-- `System.Exception`, the CoreLib class that declares the fields both constructors write. -/
abbrev exceptionClass : CIL.Extraction.TypeExpr := .object coreLibrary (.ofText "System.Exception")

/-- The runtime type of a CoreLib exception that derives from `SystemException`. -/
abbrev systemException (name : String) : RuntimeType :=
  ⟨.object coreLibrary (.ofText name),
    [.object coreLibrary (.ofText "System.SystemException"), exceptionClass]⟩

/-- The runtime type of an `ArgumentException`, and its model size: one 8-byte slot for each of its
    fifteen fields. -/
abbrev foreignType : RuntimeType := systemException "System.ArgumentException"
abbrev foreignSize : Nat := 120

/-- The runtime type of an `InvalidOperationException`, and its model size: one 8-byte slot for each
    of its fourteen fields. -/
abbrev idleType : RuntimeType := systemException "System.InvalidOperationException"
abbrev idleSize : Nat := 112

/-- `System.String System.Exception::_message`, at model offset 8. -/
abbrev exceptionMessage : ReferenceField := ⟨exceptionClass, 8⟩

/-- `System.Int32 System.Exception::_xcode`, at model offset 96. -/
abbrev exceptionCode : WordField 4 := ⟨exceptionClass, 96⟩

/-- `System.Int32 System.Exception::_HResult`, at model offset 104. -/
abbrev exceptionResult : WordField 4 := ⟨exceptionClass, 104⟩

/-- `System.String System.ArgumentException::_paramName`, at model offset 112. -/
abbrev exceptionParameter : ReferenceField := ⟨foreignType.identity, 112⟩

/-- The fields of a new exception that the constructors write. -/
def exceptionFootprint (object : Reference) : List (Reference × Nat) :=
  [exceptionCode.entry object, exceptionResult.entry object, exceptionMessage.entry object,
    exceptionParameter.entry object]

/-- The writes of `SystemException(string)`, called from the constructor of the `type` instance
    that `newobj` creates in `memory`, with the memory after each of them: `Exception()` writes
    `_xcode` and `_HResult`, `Exception(string)` writes `_message`, and `SystemException` replaces
    `_HResult`. -/
private structure SystemConstructed (memory : Memory) (type : RuntimeType) (size : Nat)
    (message : Reference) (coded resulted named system : Memory) : Prop where
  codeOwned : exceptionCode.Owned (objectMemory memory type size) ⟨memory.nextIdentity, 0⟩
  codeWritten : write (Nat.repeat Memory.enterActivation 4 (objectMemory memory type size))
    (exceptionCode.address ⟨memory.nextIdentity, 0⟩)
    (numberBytes (0xE0434352 : BitVec (8 * 4)).toNat 4) 1 = .ok coded
  resultOwned : exceptionResult.Owned coded ⟨memory.nextIdentity, 0⟩
  resultWritten : write (Nat.repeat Memory.enterActivation 1 coded)
    (exceptionResult.address ⟨memory.nextIdentity, 0⟩)
    (numberBytes (0x80131500 : BitVec (8 * 4)).toNat 4) 1 = .ok resulted
  messageOwned : exceptionMessage.Owned resulted ⟨memory.nextIdentity, 0⟩
  messageStored : storeSlot resulted (exceptionMessage.address ⟨memory.nextIdentity, 0⟩)
    (.address message) = .ok named
  systemOwned : exceptionResult.Owned named ⟨memory.nextIdentity, 0⟩
  systemWritten : write (Nat.repeat Memory.enterActivation 1 named)
    (exceptionResult.address ⟨memory.nextIdentity, 0⟩)
    (numberBytes (0x80131501 : BitVec (8 * 4)).toNat 4) 1 = .ok system
  constructed : exceptionResult.Owned system ⟨memory.nextIdentity, 0⟩
  untilNamed : Confined [exceptionCode.entry ⟨memory.nextIdentity, 0⟩,
    exceptionResult.entry ⟨memory.nextIdentity, 0⟩] (objectMemory memory type size) resulted
  framed : Confined [exceptionCode.entry ⟨memory.nextIdentity, 0⟩,
      exceptionResult.entry ⟨memory.nextIdentity, 0⟩,
      exceptionMessage.entry ⟨memory.nextIdentity, 0⟩] (objectMemory memory type size) system

/-- `SystemException(string)` completes on a new instance of an exception class when its message is
    live. -/
private theorem system_constructed {memory : Memory} {type : RuntimeType} {size : Nat}
    {message : Reference} (declared : exceptionClass ∈ type.lineage) (bounded : size < nativeLimit)
    (fits : idleSize ≤ size) (live : LiveObject (objectMemory memory type size) message) :
    ∃ coded resulted named system,
      SystemConstructed memory type size message coded resulted named system := by
  have codeOwned := WordField.fresh_owned (field := exceptionCode) memory type declared bounded
    (Nat.le_trans (by decide) fits) (by decide)
  obtain ⟨coded, codeWritten, codeWrite, codeHeld⟩ :=
    (codeOwned.after_confined (enteredCalls [] _ 4) (by simp)).store 0xE0434352
  have codeFramed := (enteredCalls _ _ 4).trans codeWrite
  have resultOwned := (WordField.fresh_owned (field := exceptionResult) memory type declared
    bounded (Nat.le_trans (by decide) fits) (by decide)).after_confined codeFramed
    (apart_of_entries rfl)
  obtain ⟨resulted, resultWritten, resultWrite, resultHeld⟩ :=
    (resultOwned.after_confined (enteredCalls [] _ 1) (by simp)).store 0x80131500
  have resultFramed := (enteredCalls _ _ 1).trans resultWrite
  have messageOwned := (((ReferenceField.fresh_holds_null (field := exceptionMessage) memory type
    declared bounded (Nat.le_trans (by decide) fits)).after_confined
    codeFramed (apart_of_entries rfl)).after_confined resultFramed (apart_of_entries rfl)).1
  obtain ⟨messageStored, messageFramed, _⟩ :=
    messageOwned.store ((live.after_confined codeFramed).after_confined resultFramed)
  have systemOwned := resultHeld.1.after_confined messageFramed (apart_of_entries rfl)
  obtain ⟨system, systemWritten, systemWrite, systemHeld⟩ :=
    (systemOwned.after_confined (enteredCalls [] _ 1) (by simp)).store 0x80131501
  have systemFramed := (enteredCalls _ _ 1).trans systemWrite
  exact ⟨coded, resulted, _, system, {
    codeOwned, codeWritten, resultOwned, resultWritten, messageOwned, messageStored, systemOwned,
    systemWritten, constructed := systemHeld.1
    untilNamed := (codeFramed.widen (by simp)).trans (resultFramed.widen (by simp))
    framed := (((codeFramed.widen (by simp)).trans (resultFramed.widen (by simp))).trans
      (messageFramed.widen (by simp))).trans (systemFramed.widen (by simp)) }⟩

#print axioms system_constructed

/-- Well-formed memory stays well-formed across nested call entries. -/
private theorem entered_formed {memory : Memory} (wellFormed : memory.WellFormed) (count : Nat) :
    (Nat.repeat Memory.enterActivation count memory).WellFormed := by
  induction count with
  | zero => exact wellFormed
  | succ count formed => exact (Memory.enterActivation_setup _).wellFormed formed

#print axioms entered_formed

/-- The constructors write fields only, so the thrown object keeps the class `newobj` gave it. -/
private theorem thrown_fault {memory final : Memory} {type : RuntimeType} {size : Nat}
    {raised : CIL.ExceptionType}
    (framed : Confined (exceptionFootprint ⟨memory.nextIdentity, 0⟩)
      (objectMemory memory type size) final)
    (identified : CIL.Extraction.runtimeException? type.identity = some raised) :
    throwFault final [.object (.address ⟨memory.nextIdentity, 0⟩)] = .thrown raised := by
  have recorded := objectMemory_runtimeTypeOf memory type size
  have typed : runtimeTypeOf final ⟨memory.nextIdentity, 0⟩ = .ok type := by
    simp only [runtimeTypeOf, liveAllocation] at recorded ⊢
    rw [framed.allocations _ (by simp [objectMemory])]
    exact recorded
  simp [throwFault, typed, identified]

#print axioms thrown_fault

/-- What every path past the null guard needs: the item is live, its owner and the receiving pool
    form as object references, and the parameter name is loaded. -/
structure Offered (memory : Memory) (pool : ManagedReference) (item name : Reference) : Prop where
  wellFormed : memory.WellFormed
  receiver : formObject memory pool = .ok (.object pool)
  owner : PooledItem.Owner.Readable memory item
  ownerForms : PooledItem.Owner.Forms memory item
  named : Loaded memory parameterName name

/-- After `Return` and the `Owner` getter have each been entered, the item's owner loads
    unchanged. -/
private theorem Offered.owner_entered {memory : Memory} {pool : ManagedReference}
    {item name : Reference} (offered : Offered memory pool item name) :
    PooledItem.Owner.Readable memory.enterActivation.enterActivation item ∧
      loadSlot memory.enterActivation.enterActivation (PooledItem.Owner.address item) =
        .ok (.object (PooledItem.Owner.of memory item)) := by
  have kept : Confined [] memory memory.enterActivation.enterActivation := enteredCalls [] memory 2
  have owner := offered.owner.frame kept (by simp)
  refine ⟨owner.1, owner.1.load.trans ?_⟩
  rw [owner.2, formObject_enterActivation, formObject_enterActivation]
  exact offered.ownerForms.formed

#print axioms Offered.owner_entered

/-- An item whose owner is another pool throws `ArgumentException` at pc 10, after the CoreLib
    constructor `ArgumentException(string, string)` has run with both literals. The receiving pool
    may be null. The exception needs 120 bytes of remaining heap budget when allocations are
    bounded. -/
theorem return_foreign_throws (memory : Memory) (pool : ManagedReference)
    (item name message : Reference) (offered : Offered memory pool item name)
    (foreign : PooledItem.Owner.of memory item ≠ pool)
    (loaded : Loaded memory foreignMessage message)
    (budget : foreignSize ≤ memory.heapBudget.getD foreignSize) :
    ∃ fuel, invoke Extracted.program fuel giveBack [.object pool, .object (.address item)] memory =
      .error ⟨giveBack, 10, .thrown .argument⟩ := by
  obtain ⟨owner, ownerLoad⟩ := offered.owner_entered
  have loadName := literalObject_of_lookup (memory := memory.enterActivation) offered.named.bound
  have loadAgain := literalObject_of_lookup (memory := memory.enterActivation.enterActivation)
    offered.named.bound
  have loadMessage := literalObject_of_lookup (memory := memory.enterActivation.enterActivation)
    loaded.bound
  -- `newobj` runs after `Return` and the `Owner` getter have each been entered.
  have allocated := allocateObject_ok (entered_formed offered.wellFormed 2) foreignType
    (size := foreignSize) budget (by decide)
  have created := objectMemory_formObject (Nat.repeat Memory.enterActivation 2 memory) foreignType
    foreignSize
  have entries := enteredCalls [] memory 2
  have kept := entries.nil_memoryBelow.trans
    ((allocateObject_effect allocated).memoryBelow.weaken entries.grows)
  have grown := Nat.le_succ_of_le entries.grows
  have messageLive := loaded.live.after_below kept loaded.live.old grown
  have nameLive := offered.named.live.after_below kept offered.named.live.old grown
  obtain ⟨coded, resulted, named, system, writes⟩ :=
    system_constructed (type := foreignType) (by decide) (by decide) (by decide) messageLive
  have messageResulted := messageLive.after_confined writes.untilNamed
  -- `ArgumentException` stores the parameter name, then replaces `_HResult`.
  have parameterOwned := ((ReferenceField.fresh_holds_null (field := exceptionParameter)
    (size := foreignSize) _ foreignType (by decide) (by decide) (by decide)).after_confined
    writes.framed (apart_of_entries rfl)).1
  have nameSystem := nameLive.after_confined writes.framed
  obtain ⟨parameterStored, parameterFramed, _⟩ := parameterOwned.store nameSystem
  have raisedOwned := writes.constructed.after_confined parameterFramed (apart_of_entries rfl)
  obtain ⟨raised, raisedWritten, raisedWrite, raisedHeld⟩ :=
    (raisedOwned.after_confined (enteredCalls [] _ 1) (by simp)).store 0x80070057
  have framed : Confined (exceptionFootprint
      ⟨(Nat.repeat Memory.enterActivation 2 memory).nextIdentity, 0⟩) _ raised :=
    ((writes.framed.widen (by simp [exceptionFootprint])).trans
      (parameterFramed.widen (by simp [exceptionFootprint]))).trans
      ((enteredCalls _ _ 1).trans (raisedWrite.widen (by simp [exceptionFootprint])))
  have thrown := thrown_fault (raised := .argument) framed (by decide)
  have objectCoded := writes.resultOwned.live
  have objectResulted := writes.messageOwned.live
  have objectNamed := writes.systemOwned.live
  have objectSystem := writes.constructed.live
  have objectParameter := raisedOwned.live
  have objectRaised := raisedHeld.1.live
  have codeWritten := writes.codeWritten
  have resultWritten := writes.resultWritten
  have systemWritten := writes.systemWritten
  dsimp only [Nat.repeat] at *
  cil_checked_steps [offered.receiver, offered.owner.live.formed, offered.named.live.formed,
    loadName, ownerLoad, owner.located, offered.ownerForms.formed, foreign, loadMessage,
    loaded.live.formed, loadAgain, allocated, created, messageLive.formed, nameLive.formed,
    codeWritten, resultWritten, writes.messageStored, messageResulted.formed, systemWritten,
    parameterStored, nameSystem.formed, raisedWritten, thrown, writes.codeOwned.located,
    writes.resultOwned.located, writes.messageOwned.located, writes.systemOwned.located,
    parameterOwned.located, raisedOwned.located]

#print axioms return_foreign_throws

/-- An item that is idle in the pool throws `InvalidOperationException` at pc 16, after the CoreLib
    constructor `InvalidOperationException(string)` has run with the literal message. The exception
    needs 112 bytes of remaining heap budget when allocations are bounded. -/
theorem return_idle_throws (memory : Memory) (pool : ManagedReference)
    (item name message : Reference) (offered : Offered memory pool item name)
    (owned : PooledItem.Owner.of memory item = pool)
    (rented : PooledItem.IsRented.Readable memory item)
    (idle : PooledItem.IsRented.of memory item = 0)
    (loaded : Loaded memory idleMessage message)
    (budget : idleSize ≤ memory.heapBudget.getD idleSize) :
    ∃ fuel, invoke Extracted.program fuel giveBack [.object pool, .object (.address item)] memory =
      .error ⟨giveBack, 16, .thrown .invalidOperation⟩ := by
  obtain ⟨owner, ownerLoad⟩ := offered.owner_entered
  rw [owned] at ownerLoad
  have loadName := literalObject_of_lookup (memory := memory.enterActivation) offered.named.bound
  have loadMessage := literalObject_of_lookup
    (memory := memory.enterActivation.enterActivation.enterActivation) loaded.bound
  have flag := rented.frame (enteredCalls [] memory 3) (by simp)
  have flagFacts := (flag.2.trans idle) ▸ flag.1.facts
  -- `newobj` runs after `Return` and the `Owner` and `IsRented` getters have each been entered.
  have allocated := allocateObject_ok (entered_formed offered.wellFormed 3) idleType
    (size := idleSize) budget (by decide)
  have created := objectMemory_formObject (Nat.repeat Memory.enterActivation 3 memory) idleType
    idleSize
  have entries := enteredCalls [] memory 3
  have kept := entries.nil_memoryBelow.trans
    ((allocateObject_effect allocated).memoryBelow.weaken entries.grows)
  have grown := Nat.le_succ_of_le entries.grows
  have messageLive := loaded.live.after_below kept loaded.live.old grown
  obtain ⟨coded, resulted, named, system, writes⟩ :=
    system_constructed (type := idleType) (by decide) (by decide) (by decide) messageLive
  have messageResulted := messageLive.after_confined writes.untilNamed
  obtain ⟨raised, raisedWritten, raisedWrite, raisedHeld⟩ :=
    (writes.constructed.after_confined (enteredCalls [] _ 1) (by simp)).store 0x80131509
  have framed : Confined (exceptionFootprint
      ⟨(Nat.repeat Memory.enterActivation 3 memory).nextIdentity, 0⟩) _ raised :=
    (writes.framed.widen (by simp [exceptionFootprint])).trans
      ((enteredCalls _ _ 1).trans (raisedWrite.widen (by simp [exceptionFootprint])))
  have thrown := thrown_fault (raised := .invalidOperation) framed (by decide)
  have objectCoded := writes.resultOwned.live
  have objectResulted := writes.messageOwned.live
  have objectNamed := writes.systemOwned.live
  have objectSystem := writes.constructed.live
  have objectRaised := raisedHeld.1.live
  have codeWritten := writes.codeWritten
  have resultWritten := writes.resultWritten
  have systemWritten := writes.systemWritten
  dsimp only [Nat.repeat] at *
  cil_checked_steps [offered.receiver, offered.owner.live.formed, offered.named.live.formed,
    loadName, ownerLoad, owner.located, flagFacts, loadMessage, loaded.live.formed, allocated,
    created, messageLive.formed, codeWritten, resultWritten, writes.messageStored,
    messageResulted.formed, systemWritten, raisedWritten, thrown, writes.codeOwned.located,
    writes.resultOwned.located, writes.messageOwned.located, writes.systemOwned.located,
    writes.constructed.located]

#print axioms return_idle_throws

/-- A reference that forms still forms after a confined run. -/
private theorem formed_after {footprint : List (Reference × Nat)} {memory after : Memory}
    {value : ManagedReference} (wellFormed : memory.WellFormed)
    (formed : formObject memory value = .ok (.object value))
    (framed : Confined footprint memory after) :
    formObject after value = .ok (.object value) := by
  cases value with
  | null => exact formed
  | address reference =>
    exact ((LiveObject.of_formed wellFormed formed).after_confined framed).formed

#print axioms formed_after

/-- The fields of a returned item that `Return` writes: its rented flag, payload and link. -/
def itemFootprint (item : Reference) : List (Reference × Nat) :=
  [PooledItem.IsRented.entry item, PooledItem.Payload.entry item, PooledItem.NextFree.entry item]

/-- The fields `Return` may write: those of the item, the pool's free list and its idle count. -/
def returnFootprint (pool item : Reference) : List (Reference × Nat) :=
  itemFootprint item ++ [ItemPool._free.entry pool, ItemPool._freeCount.entry pool]

/-- `Return` takes back an item that its pool rented out: it clears the rented flag and the payload,
    links the item to the old head of the free list, makes it the new head and counts one more idle
    item. It writes nothing else. -/
theorem return_accepts (memory : Memory) (pool item name : Reference)
    (offered : Offered memory (.address pool) item name)
    (owned : PooledItem.Owner.of memory item = .address pool)
    (distinct : pool.allocation ≠ item.allocation)
    (rented : PooledItem.IsRented.Owned memory item)
    (out : PooledItem.IsRented.of memory item = 1)
    (payload : PooledItem.Payload.Owned memory item)
    (link : PooledItem.NextFree.Owned memory item)
    (free : ItemPool._free.Owned memory pool) (forms : ItemPool._free.Forms memory pool)
    (count : ItemPool._freeCount.Owned memory pool) :
    ∃ fuel final, invoke Extracted.program fuel giveBack
        [.object (.address pool), .object (.address item)] memory = .ok (final, []) ∧
      Confined (returnFootprint pool item) memory final ∧
      PooledItem.IsRented.Holds final item 0 ∧ PooledItem.Payload.Holds final item 0 ∧
      PooledItem.NextFree.Holds final item (ItemPool._free.of memory pool) ∧
      ItemPool._free.Holds final pool (.address item) ∧
      ItemPool._freeCount.Holds final pool (ItemPool._freeCount.of memory pool + 1) := by
  obtain ⟨owner, ownerLoad⟩ := offered.owner_entered
  rw [owned] at ownerLoad
  have loadName := literalObject_of_lookup (memory := memory.enterActivation) offered.named.bound
  have flag := rented.toReadable.frame (enteredCalls [] memory 3) (by simp)
  have flagFacts := (flag.2.trans out) ▸ flag.1.facts
  -- `Return`, both getters and the setter have each been entered when the flag is cleared.
  obtain ⟨cleared, clearWritten, clearWrite, clearHeld⟩ :=
    (rented.after_confined (enteredCalls [] _ 4) (by simp)).store 0
  have clearFramed := (enteredCalls _ memory 4).trans clearWrite
  have payloadCleared := payload.after_confined clearFramed (apart_of_entries rfl)
  obtain ⟨emptied, emptyWritten, emptyWrite, emptyHeld⟩ :=
    (payloadCleared.after_confined (enteredCalls [] _ 1) (by simp)).store 0
  have emptyFramed := (enteredCalls _ cleared 1).trans emptyWrite
  have linkEmptied := (link.after_confined clearFramed (apart_of_entries rfl)).after_confined
    emptyFramed (apart_of_entries rfl)
  have itemFramed : Confined (itemFootprint item) memory emptied :=
    (clearFramed.widen (by simp [itemFootprint])).trans
      (emptyFramed.widen (by simp [itemFootprint]))
  -- The pool and the item are different objects, so writing one keeps every field of the other.
  have poolApart : ∀ {offset width : Nat}, ∀ entry ∈ itemFootprint item,
      Apart ⟨pool.allocation, offset⟩ width entry := fun entry member => by
    simp only [itemFootprint, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl <;> exact Or.inl distinct
  have freeEmptied := free.holds.after_confined itemFramed poolApart
  have headFormed := formed_after offered.wellFormed forms itemFramed
  have headLoad := freeEmptied.1.toReadable.load.trans (freeEmptied.2.symm ▸ headFormed)
  rw [freeEmptied.2] at headLoad
  obtain ⟨linkStored, linkFramed, linkHeld⟩ := linkEmptied.store_formed headFormed
  have linkWidened := linkFramed.widen (large := itemFootprint item) (by simp [itemFootprint])
  have itemLinked := linkHeld.1.live
  have freeLinked := freeEmptied.1.after_confined linkWidened poolApart
  obtain ⟨freeStored, freeFramed, freeHeld⟩ := freeLinked.store itemLinked
  have countStored := (count.holds.after_confined (itemFramed.trans linkWidened)
    poolApart).after_confined freeFramed (apart_of_entries rfl)
  have countFacts := countStored.2 ▸ countStored.1.facts
  obtain ⟨counted, countWritten, countFramed, countHeld⟩ :=
    countStored.1.store (ItemPool._freeCount.of memory pool + 1)
  have itemCleared := clearHeld.1.live
  have itemEmptied := emptyHeld.1.live
  have poolEmptied := freeEmptied.1.live
  have poolLinked := freeLinked.live
  rw [exists_comm]
  simp only [exists_and_right]
  refine ⟨counted, ?_, ?_, ?_, ?_, ?_, freeHeld.after_confined countFramed (apart_of_entries rfl),
    countHeld⟩
  · dsimp only [Nat.repeat] at *
    cil_checked_steps [offered.receiver, offered.owner.live.formed, offered.named.live.formed,
      loadName, ownerLoad, owner.located, flagFacts, rented.located, clearWritten,
      payloadCleared.located, emptyWritten, headLoad, linkEmptied.located, linkStored,
      freeLinked.located, freeStored, countFacts, countWritten]
  · exact (((itemFramed.trans linkWidened).widen fun _ => List.mem_append_left _).trans
      (freeFramed.widen (by simp))).trans (countFramed.widen (by simp))
  · exact (((clearHeld.after_confined emptyFramed (apart_of_entries rfl)).after_confined linkFramed
      (apart_of_entries rfl)).after_confined freeFramed (apart_of_entries rfl)).after_confined
      countFramed (apart_of_entries rfl)
  · refine ((emptyHeld.after_confined linkFramed (apart_of_entries rfl)).after_confined freeFramed
      (apart_of_entries rfl)).after_confined countFramed fun entry member => ?_
    simp only [List.mem_singleton] at member
    subst member
    exact Or.inl distinct.symm
  · exact (linkHeld.after_confined freeFramed (apart_of_entries rfl)).after_confined countFramed
      (apart_of_entries rfl)

#print axioms return_accepts

/-- The package whose methods these theorems invoke, as the audited translation selects it. -/
private def returnEntry : CIL.Extraction.ProgramEntry :=
  (Extracted.translation_valid.entry .net11WinX64).get (by cil_kernel_rfl)

/-- What the startup memory binds `text` to, whether `reference` forms an object in it, and whether
    that object is older than every later allocation. -/
private def startup (initial : Memory) (text : String) (reference : Reference) :=
  (initial.literals.lookup text, formObject initial (.address reference),
    decide (reference.allocation < initial.nextIdentity))

/-- `startup` of a literal that the loader has bound to `reference`. -/
private abbrev present (reference : Reference) : Option Reference × ExecutionResult Value × Bool :=
  (some reference, .ok (.object (.address reference)), true)

/-- The loader binds the parameter name and both messages for every heap budget. -/
private theorem startup_literals :
    (fun budget => (returnEntry.initialMemory budget).toOption.map fun initial =>
      (startup initial parameterName ⟨0, 0⟩, startup initial foreignMessage ⟨1, 0⟩,
        startup initial idleMessage ⟨2, 0⟩)) =
      fun _ => some (present ⟨0, 0⟩, present ⟨1, 0⟩, present ⟨2, 0⟩) := by
  cil_kernel_rfl

#print axioms startup_literals

/-- A literal of the startup memory is still loaded after a successful setup call. -/
private theorem loaded_after {initial memory : Memory} {text : String} {reference : Reference}
    {setup : CIL.Program} {steps method : Nat} {args values : List Value}
    (found : startup initial text reference = present reference)
    (called : invoke setup steps method args initial = .ok (memory, values))
    (wellFormed : memory.WellFormed) : Loaded memory text reference := by
  simp only [startup, present, Prod.mk.injEq, decide_eq_true_eq] at found
  obtain ⟨bound, formed, old⟩ := found
  have kept := invoke_preserves_caller_allocations _ _ _ _ _ _ _ called
  refine ⟨(invoke_literals called).symm ▸ bound, LiveObject.of_formed wellFormed ?_⟩
  rw [formObject_of_allocation (kept.lookup _ old)]
  exact formed

#print axioms loaded_after

/-- The certified image supplies the literals that the theorems above assume. After a successful
    setup call from its startup memory, the parameter name and both messages are still loaded. -/
theorem return_literals_after_setup (heapBytes : Option Nat) :
    ∃ image initial, Extracted.translation_valid.entry .net11WinX64 = some image ∧
      image.methods = Extracted.program ∧ image.initialMemory heapBytes = .ok initial ∧
      ∀ (setup : CIL.Program) (steps method : Nat) (args values : List Value) (memory : Memory),
        invoke setup steps method args initial = .ok (memory, values) → memory.WellFormed →
        ∃ name foreign idle, Loaded memory parameterName name ∧
          Loaded memory foreignMessage foreign ∧ Loaded memory idleMessage idle := by
  have observed := congrFun startup_literals heapBytes
  cases loaded : returnEntry.initialMemory heapBytes with
  | error fault => simp [loaded, Except.toOption] at observed
  | ok initial =>
    simp only [loaded, Except.toOption, Option.map_some, Option.some.injEq,
      Prod.mk.injEq] at observed
    obtain ⟨name, foreign, idle⟩ := observed
    refine ⟨returnEntry, initial, by simp only [returnEntry, Option.some_get],
      by cil_kernel_rfl, loaded, fun setup steps method args values memory called wellFormed => ?_⟩
    exact ⟨_, _, _, loaded_after name called wellFormed, loaded_after foreign called wellFormed,
      loaded_after idle called wellFormed⟩

#print axioms return_literals_after_setup

/-- The success path, the three exceptions and the literals the loader supplies, audited as one
    theorem. -/
theorem correctness : type_of% @return_accepts ∧ type_of% @return_null_item_throws ∧
    type_of% @return_foreign_throws ∧ type_of% @return_idle_throws ∧
    type_of% @return_literals_after_setup :=
  ⟨return_accepts, return_null_item_throws, return_foreign_throws, return_idle_throws,
    return_literals_after_setup⟩

#print axioms correctness

end ExampleProof
