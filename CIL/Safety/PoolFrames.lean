import CIL.Safety.ArrayPoolContracts
import CIL.Safety.LoopFrames

/-!
# Frames across pool rentals

A rent allocates a fresh array, and a return changes nothing but the returned rental's own
allocation, so both keep every allocation, byte, authority and reference slot older than the
rental (`rentArray_below`, `returnArray_below`). That is what a loop frame needs of a step:
`LoopFrame.after_rent` and `LoopFrame.after_return` carry the frame facts across them, the second
for a rental the frame took after entry, above its homes. `LoopFrame.after_below` is the rule
both use, for any change that keeps memory below a watermark above the caller's storage and the
frame's homes; a return revokes write authority over the rental, so `LoopFrame.after_confined`
does not apply to it.

Frame entry, local stores, byte writes and frame exit keep the pool state (`enterFrame_pools`,
`storeLocal_pools`, `write_pools`, `leaveFrame_pools`), which a pooled method's contract uses to
state that its caller's rentals and shared pools are as they were.
-/

namespace CIL.Safety

/-! ## Rents and returns -/

/-- Recording a rental changes only the bytes of its own allocation, at `memory`'s watermark. -/
theorem rentedMemory_below (memory allocated : Memory) (view : ArrayView)
    (choice : PoolRentChoice) (remaining : List PoolRentChoice) (cells : Nat → Cell) :
    MemoryBelow memory.nextIdentity allocated
      (rentedMemory memory allocated view memory.nextIdentity choice remaining cells) :=
  ⟨fun _ _ => rfl,
    fun identity old offset => by
      simp only [rentedMemory, beq_iff_eq, Nat.ne_of_lt old, ite_false],
    fun _ _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩
#print axioms rentedMemory_below

/-- A rent keeps all memory older than the rental, which takes the next identity. -/
theorem rentArray_below {memory result : Memory} {element : CIL.ArrayElement}
    {receiver : ManagedReference} {minimumLength : BitVec 32} {view : ArrayView}
    (rented : rentArray memory element receiver minimumLength = .ok (view, result)) :
    MemoryBelow memory.nextIdentity memory result := by
  unfold rentArray at rented
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at rented
  repeat' first
    | solve | exact (allocateArray_effect (by assumption)).below.trans (rentedMemory_below ..)
    | cases rented
    | split at rented
#print axioms rentArray_below

/-- A rent adds its array's identity, the next one, to the outstanding obligations. -/
theorem rentArray_obligations {memory result : Memory} {element : CIL.ArrayElement}
    {receiver : ManagedReference} {minimumLength : BitVec 32} {view : ArrayView}
    (rented : rentArray memory element receiver minimumLength = .ok (view, result)) :
    result.pools.obligations = memory.nextIdentity :: memory.pools.obligations := by
  unfold rentArray at rented
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at rented
  repeat' first
    | cases rented
    | split at rented
  all_goals
    simp only [rentedMemory, PoolState.obligations, PoolState.outstanding, Bool.not_false,
      List.filter_cons_of_pos, List.map_cons]
    congr 1
    unfold consumePoolStorage
    split
    · rfl
    · rfl
    · simp only [List.filter_map, List.map_map, Function.comp_def, apply_ite PoolLease.returned,
        apply_ite PoolLease.identity, ite_self]
#print axioms rentArray_obligations

/-- A return changes nothing below the returned rental's allocation, and keeps the watermark. -/
theorem returnArray_below {memory result : Memory} {element : CIL.ArrayElement}
    {receiver : ManagedReference} {view : ArrayView} {clear : Bool} {reference : Reference}
    (returned : returnArray memory element receiver view clear = .ok result)
    (located : view.reference = .address reference) :
    MemoryBelow reference.allocation memory result ∧
      result.nextIdentity = memory.nextIdentity := by
  unfold returnArray at returned
  simp only [located, Bind.bind, Except.bind, Pure.pure, Except.pure] at returned
  repeat' first
    | cases returned
    | split at returned
  all_goals
    have identity := List.find?_some (by assumption)
    simp only [beq_iff_eq] at identity
    exact ⟨⟨fun _ _ => rfl,
      fun id old offset => returnedMemory_other _ _ _ id offset (identity ▸ Nat.ne_of_lt old),
      fun id old offset writing => returnedMemory_otherAuthority _ _ _ writing ⟨id, offset⟩
        (identity ▸ Nat.ne_of_lt old),
      fun _ _ _ => rfl, fun _ _ => rfl⟩, rfl⟩
#print axioms returnArray_below

/-- Marking a rental returned removes its identity from the outstanding obligations. -/
theorem returnedMemory_obligations (memory : Memory) (lease : PoolLease) (clear : Bool) :
    (returnedMemory memory lease clear).pools.obligations =
      memory.pools.obligations.filter (· != lease.identity) := by
  simp only [returnedMemory, PoolState.obligations, PoolState.outstanding]
  induction memory.pools.leases with
  | nil => rfl
  | cons entry rest induction =>
    by_cases same : entry.identity = lease.identity <;> by_cases done : entry.returned <;>
      simp_all
#print axioms returnedMemory_obligations

/-- A return removes the returned rental's identity from the outstanding obligations. -/
theorem returnArray_obligations {memory result : Memory} {element : CIL.ArrayElement}
    {receiver : ManagedReference} {view : ArrayView} {clear : Bool} {reference : Reference}
    (returned : returnArray memory element receiver view clear = .ok result)
    (located : view.reference = .address reference) :
    result.pools.obligations = memory.pools.obligations.filter (· != reference.allocation) := by
  unfold returnArray at returned
  simp only [located, Bind.bind, Except.bind, Pure.pure, Except.pure] at returned
  repeat' first
    | cases returned
    | split at returned
  all_goals
    have identity := List.find?_some (by assumption)
    simp only [beq_iff_eq] at identity
    rw [returnedMemory_obligations, identity]
#print axioms returnArray_obligations

/-- Well-formed memory has no outstanding rental at its next identity, so returning the rental
    a rent takes there leaves the obligations as they were before it. -/
theorem Memory.WellFormed.obligations_returned {memory : Memory} (formed : memory.WellFormed) :
    (memory.nextIdentity :: memory.pools.obligations).filter (· != memory.nextIdentity) =
      memory.pools.obligations := by
  simp only [bne_self_eq_false, Bool.false_eq_true, not_false_eq_true, List.filter_cons_of_neg]
  rw [List.filter_eq_self]
  intro identity member
  simp only [PoolState.obligations, PoolState.outstanding, List.mem_map, List.mem_filter] at member
  obtain ⟨lease, ⟨recorded, _⟩, rfl⟩ := member
  have bounded := formed.pools lease.identity (by
    simp only [PoolState.identities, List.mem_append, List.mem_flatMap]
    exact Or.inr ⟨lease, recorded, by simp⟩)
  simp only [bne_iff_ne, ne_eq]
  omega
#print axioms Memory.WellFormed.obligations_returned

/-! ## Frames -/

/-- Every byte home among `slots` lies in an allocation below `watermark`. -/
def HomesBelow (watermark : Nat) (slots : List LocalSlot) : Prop :=
  ∀ (index : Nat) (kind : CIL.LocalKind) (home : Reference),
    slots[index]? = some (LocalSlot.bytes kind home) → home.allocation < watermark

/-- Write authority over homes below a watermark survives a change that keeps that memory. -/
theorem WritableHomes.after_below_homes {before after : Memory} {watermark lower : Nat}
    {kinds : List CIL.LocalKind} {slots : List LocalSlot}
    (homes : WritableHomes before lower kinds slots) (kept : MemoryBelow watermark before after)
    (low : HomesBelow watermark slots) :
    WritableHomes after lower kinds slots := by
  induction homes with
  | nil lower => exact .nil lower
  | cons reference kind fresh writable tail induction =>
    exact .cons reference kind fresh
      ((kept.access reference (low 0 kind reference rfl) _ 1 true).trans writable)
      (induction fun index => low (index + 1))
  | skip notHome tail induction =>
    exact .skip notHome (induction fun index => low (index + 1))
#print axioms WritableHomes.after_below_homes

variable {footprint : List (Reference × Nat)} {caller current after : Memory}
  {kinds : List CIL.LocalKind} {slots : List LocalSlot} {known : Nat → Option CIL.Value}

/-- The frame's homes lie below the watermark of the memory it is proved at. -/
theorem LoopFrame.homes_below (frame : LoopFrame footprint caller current kinds slots known) :
    HomesBelow current.nextIdentity slots := fun _ _ _ slot =>
  frame.wellFormed.access_bound (frame.homes.writable_at slot)
#print axioms LoopFrame.homes_below

/-- A change that keeps all memory below `watermark` keeps the frame facts, when the watermark
    lies above the caller's storage and every home and the change allocates nothing in their
    place. -/
theorem LoopFrame.after_below {watermark : Nat}
    (frame : LoopFrame footprint caller current kinds slots known)
    (kept : MemoryBelow watermark current after) (formed : after.WellFormed)
    (above : caller.nextIdentity ≤ watermark) (grows : current.nextIdentity ≤ after.nextIdentity)
    (low : HomesBelow watermark slots) :
    LoopFrame footprint caller after kinds slots known :=
  ⟨frame.confined.then_below_since (kept.weaken above) (Nat.le_trans frame.confined.grows grows),
    formed,
    frame.homes.after_below_homes kept low, fun index value specified => by
      obtain ⟨kind, home, stored, number, slot, fits, result, loaded⟩ :=
        frame.snapshots index value specified
      exact ⟨kind, home, stored, number, slot, fits, result,
        (kept.read home (low index kind home slot) _ 1).trans loaded⟩⟩
#print axioms LoopFrame.after_below

/-- A rent keeps the frame facts. -/
theorem LoopFrame.after_rent {element : CIL.ArrayElement} {receiver : ManagedReference}
    {minimumLength : BitVec 32} {view : ArrayView}
    (frame : LoopFrame footprint caller current kinds slots known)
    (rented : rentArray current element receiver minimumLength = .ok (view, after)) :
    LoopFrame footprint caller after kinds slots known :=
  frame.after_below (rentArray_below rented)
    ((rentArray_effect rented).1.wellFormed frame.wellFormed) frame.confined.grows
    (rentArray_effect rented).1.allocations.next frame.homes_below
#print axioms LoopFrame.after_rent

/-- The return of a rental the frame took after entry keeps the frame facts, when the frame's
    homes lie below the rental, as they do when the frame at the rent shows them below its
    watermark (`LoopFrame.homes_below`). -/
theorem LoopFrame.after_return {element : CIL.ArrayElement} {receiver : ManagedReference}
    {view : ArrayView} {clear : Bool} {reference : Reference}
    (frame : LoopFrame footprint caller current kinds slots known)
    (returned : returnArray current element receiver view clear = .ok after)
    (located : view.reference = .address reference)
    (fresh : caller.nextIdentity ≤ reference.allocation)
    (low : HomesBelow reference.allocation slots) :
    LoopFrame footprint caller after kinds slots known :=
  have kept := returnArray_below returned located
  frame.after_below kept.1 ((returnArray_effect returned).wellFormed frame.wellFormed) fresh
    (Nat.le_of_eq kept.2.symm) low
#print axioms LoopFrame.after_return

/-! ## Pool state -/

/-- A checked byte write keeps the pool state. -/
theorem write_pools {memory result : Memory} {reference : Reference}
    {bytes : List (BitVec 8)} {alignment : Nat}
    (written : write memory reference bytes alignment = .ok result) :
    result.pools = memory.pools := by
  unfold write at written
  cases checked : access memory reference bytes.length alignment true <;>
    simp only [checked, Bind.bind, Except.bind, Pure.pure, Except.pure] at written
  · cases written
  · cases written; rfl
#print axioms write_pools

/-- A checked snapshot write keeps the pool state. -/
theorem writeSnapshot_pools {memory result : Memory} {reference : Reference}
    {bytes : List (BitVec 8 × Bool)} {alignment : Nat}
    (written : writeSnapshot memory reference bytes alignment = .ok result) :
    result.pools = memory.pools := by
  unfold writeSnapshot at written
  cases plain : write memory reference (bytes.map Prod.fst) alignment <;>
    simp only [plain, Bind.bind, Except.bind, Pure.pure, Except.pure] at written
  · cases written
  · cases written
    have kept := write_pools plain
    exact kept
#print axioms writeSnapshot_pools

/-- Storing a span holder keeps the pool state across both byte writes and the field store. -/
theorem storeHolder_pools {memory result : Memory} {home : Reference} {size : Nat}
    {field : SpanField} {bytes : List (BitVec 8) × List (BitVec 8)} {view : SpanView}
    (stored : storeHolder memory home size field bytes view = .ok result) :
    result.pools = memory.pools := by
  obtain ⟨_, _, front, back, assigned⟩ := storeHolder_cases stored
  obtain ⟨-, rfl⟩ := storeSpanField_ok assigned
  exact (write_pools back).trans (write_pools front)
#print axioms storeHolder_pools

/-- Storing a local keeps the pool state. -/
theorem storeLocal_pools {memory result : Memory} {slot stored : LocalSlot} {value : Value}
    (assigned : storeLocal memory slot value = .ok (stored, result)) :
    result.pools = memory.pools := by
  unfold storeLocal at assigned
  repeat' first
    | rfl
    | solve | exact storeHolder_pools (by assumption)
    | solve | exact write_pools (checkedAt_ok (by assumption))
    | solve | exact writeSnapshot_pools (checkedAt_ok (by assumption))
    | cases assigned
    | split at assigned
    | simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at assigned
#print axioms storeLocal_pools

/-- Allocating a frame home keeps the pool state. -/
theorem allocateHome_pools {memory result : Memory} {activation width alignment : Nat}
    {reserved : List (Nat × Nat)} {home : Reference}
    (allocated : allocateHome memory activation width alignment reserved = .ok (home, result)) :
    result.pools = memory.pools := by
  unfold allocateHome allocate at allocated
  repeat' first
    | rfl
    | cases allocated
    | split at allocated
    | simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, checkedAt, Except.mapError]
        at allocated
#print axioms allocateHome_pools

/-- Creating one local keeps the pool state. -/
theorem makeLocal_pools {memory result : Memory} {activation : Nat} {kind : CIL.LocalKind}
    {initial : CIL.Value} {slot : LocalSlot} {owned : List AllocationId}
    (made : makeLocal activation kind initial memory = .ok (slot, owned, result)) :
    result.pools = memory.pools := by
  unfold makeLocal at made
  repeat' first
    | rfl
    | solve | exact allocateHome_pools (by assumption)
    | solve | rw [storeLocal_pools (by assumption), allocateHome_pools (by assumption)]
    | solve | simp only [initStructHome]; exact allocateHome_pools (by assumption)
    | cases made
    | split at made
    | simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at made
#print axioms makeLocal_pools

/-- Creating a list of locals keeps the pool state. -/
theorem makeLocals_pools {activation : Nat} {kinds : List CIL.LocalKind}
    {initializers : List CIL.Value} {memory result : Memory} {slots : List LocalSlot}
    {owned : List AllocationId}
    (made : makeLocals activation kinds initializers memory = .ok (slots, owned, result)) :
    result.pools = memory.pools := by
  induction kinds generalizing initializers memory slots owned with
  | nil =>
    cases initializers <;> simp [makeLocals, Pure.pure, Except.pure] at made
    obtain ⟨-, -, rfl⟩ := made
    rfl
  | cons kind kinds induction =>
    cases initializers with
    | nil => simp [makeLocals] at made
    | cons initial initializers =>
      simp only [makeLocals, Bind.bind, Except.bind, Pure.pure, Except.pure] at made
      cases first : makeLocal activation kind initial memory with
      | error _ => simp [first] at made
      | ok local_ =>
        obtain ⟨slot, firstOwned, middle⟩ := local_
        simp only [first] at made
        cases rest : makeLocals activation kinds initializers middle with
        | error _ => simp [rest] at made
        | ok locals =>
          obtain ⟨restSlots, restOwned, last⟩ := locals
          simp only [rest, Except.ok.injEq, Prod.mk.injEq] at made
          obtain ⟨-, -, rfl⟩ := made
          rw [induction rest, makeLocal_pools first]
#print axioms makeLocals_pools

/-- Creating parameter homes keeps the pool state. -/
theorem makeParameterHomes_pools {activation : Nat} {parameters : List (Nat × CIL.LocalKind)}
    {args : List Value} {memory result : Memory} {homes : List (Nat × LocalSlot)}
    {owned : List AllocationId}
    (made : makeParameterHomes activation parameters args memory = .ok (homes, owned, result)) :
    result.pools = memory.pools := by
  induction parameters generalizing memory homes owned with
  | nil =>
    simp only [makeParameterHomes, Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq]
      at made
    obtain ⟨-, -, rfl⟩ := made
    rfl
  | cons parameter parameters induction =>
    obtain ⟨index, kind⟩ := parameter
    simp only [makeParameterHomes, Bind.bind, Except.bind, Pure.pure, Except.pure] at made
    cases found : args[index]? with
    | none => simp [found] at made
    | some value =>
      simp only [found] at made
      cases first : makeLocal activation kind .unmodeled memory with
      | error _ => simp [first] at made
      | ok local_ =>
        obtain ⟨slot, firstOwned, middle⟩ := local_
        simp only [first] at made
        cases store : storeLocal middle slot value with
        | error _ => simp [store] at made
        | ok assigned =>
          obtain ⟨_, stored⟩ := assigned
          simp only [store] at made
          cases rest : makeParameterHomes activation parameters args stored with
          | error _ => simp [rest] at made
          | ok rested =>
            obtain ⟨restHomes, restOwned, last⟩ := rested
            simp only [rest, Except.ok.injEq, Prod.mk.injEq] at made
            obtain ⟨-, -, rfl⟩ := made
            rw [induction rest, storeLocal_pools store, makeLocal_pools first]
#print axioms makeParameterHomes_pools

/-- Entering a frame without opaque vector locals keeps the pool state. -/
theorem enterFrame_pools {body : CIL.Method} {args : List Value} {memory result : Memory}
    {frame : Frame} (noOpaque : body.opaqueVectorLocals = [])
    (entered : enterFrame body args memory = .ok (frame, result)) :
    result.pools = memory.pools := by
  rw [enterFrame_of_no_opaque body args memory noOpaque] at entered
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at entered
  split at entered
  · simp at entered
  · rename_i locals made
    obtain ⟨slots, owned, middle⟩ := locals
    split at entered
    · simp at entered
    · rename_i homes parameters
      obtain ⟨_, _, last⟩ := homes
      simp only [Except.ok.injEq, Prod.mk.injEq] at entered
      obtain ⟨-, rfl⟩ := entered
      rw [makeParameterHomes_pools parameters, makeLocals_pools made]
      rfl
#print axioms enterFrame_pools

/-- Leaving a frame keeps the pool state. -/
theorem leaveFrame_pools (frame : Frame) (memory : Memory) :
    (leaveFrame frame memory).pools = memory.pools := by
  unfold leaveFrame
  generalize frame.owned = owned
  induction owned generalizing memory with
  | nil => rfl
  | cons identity owned induction =>
    simp only [List.foldl_cons]
    exact (induction _).trans rfl
#print axioms leaveFrame_pools

end CIL.Safety
