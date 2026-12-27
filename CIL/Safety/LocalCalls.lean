import CIL.Safety.LoopFrames

/-!
# Checked calls that write private local homes

These rules extend the existing frame and snapshot evidence to helper outputs. A written home
gets its value from the helper's checked postcondition; every retained snapshot needs separation
from the complete helper footprint. Writable storage alone never supplies initialized contents.
-/

namespace CIL.Safety

/-- Complete typed storage remains complete after a confined helper, even when the helper
    initializes previously unknown homes. -/
theorem CompleteWritableHomes.after_confined {before after : Memory} {lower : Nat}
    {kinds slots} {footprint : List (Reference × Nat)}
    (homes : CompleteWritableHomes before lower kinds slots)
    (confined : Confined footprint before after) (formed : before.WellFormed) :
    CompleteWritableHomes after lower kinds slots :=
  ⟨homes.writable.after_confined confined formed, homes.complete⟩

#print axioms CompleteWritableHomes.after_confined

/-- A helper's checked readback replaces the destination's previous snapshot. Only other
    homes proved apart from every helper write retain their previous values. -/
theorem LocalSnapshots.after_helper_write {before after : Memory}
    {slots : List LocalSlot} {known : Nat → Option CIL.Value}
    {footprint : List (Reference × Nat)}
    (snapshots : LocalSnapshots before slots known) (formed : before.WellFormed)
    (confined : Confined footprint before after)
    (index : Nat) (kind : CIL.LocalKind) (home : Reference) (stored : CIL.Value) (number : Nat)
    (slot : slots[index]? = some (.bytes kind home))
    (fits : localNumber kind stored = .ok number)
    (loaded : read after home (localWidth kind) 1 = .ok (numberBytes number (localWidth kind)))
    (apart : ∀ other value otherKind otherHome, other ≠ index → known other = some value →
      slots[other]? = some (.bytes otherKind otherHome) →
      ∀ entry ∈ footprint, Apart otherHome (localWidth otherKind) entry) :
    LocalSnapshots after slots (rememberLocal known index (localResult kind stored)) := by
  apply snapshots.after_effect index kind home stored number slot fits loaded
  intro other value otherKind otherHome _ different previous otherSlot readback
  exact confined.read_apart formed readback
    (apart other value otherKind otherHome different previous otherSlot)

#print axioms LocalSnapshots.after_helper_write

/-- Singleton-footprint helper write preserving all other snapshots via `WritableHomes.distinct`,
    avoiding per-call membership-elimination lambdas during stepping. -/
theorem LocalSnapshots.after_singleton_helper_write {entered before after : Memory}
    {boundary width : Nat} {kinds slots} {known : Nat → Option CIL.Value}
    (snapshots : LocalSnapshots before slots known) (formed : before.WellFormed)
    (homes : WritableHomes entered boundary kinds slots)
    (index : Nat) (kind : CIL.LocalKind) (home : Reference)
    (confined : Confined [(home, width)] before after)
    (stored : CIL.Value) (number : Nat)
    (slot : slots[index]? = some (.bytes kind home))
    (fits : localNumber kind stored = .ok number)
    (loaded : read after home (localWidth kind) 1 = .ok (numberBytes number (localWidth kind))) :
    LocalSnapshots after slots (rememberLocal known index (localResult kind stored)) :=
  snapshots.after_helper_write formed confined index kind home stored number slot fits loaded
    (fun other _ otherKind otherHome diff _ otherSlot entry member => by
      have eqEntry := List.mem_singleton.mp member
      subst eqEntry
      exact Or.inl (homes.distinct other index otherKind kind otherHome home diff otherSlot slot))

#print axioms LocalSnapshots.after_singleton_helper_write

/-- A read of a number's `width`-byte encoding is a read of its `8 * width`-bit word, so a
    callee's readback stated over any natural number fits a word or vector home. -/
theorem read_numberBytes_bitVec_ofNat {memory : Memory} {reference : Reference}
    {size alignment bits width number : Nat} (sized : bits = 8 * width)
    (loaded : read memory reference size alignment = .ok (numberBytes number width)) :
    read memory reference size alignment =
      .ok (numberBytes (BitVec.ofNat bits number).toNat width) := by
  rw [numberBytes_bitVec_ofNat number sized]
  exact loaded

#print axioms read_numberBytes_bitVec_ofNat

/-- Forget snapshots for the slot indices listed in `written`, leaving every other slot intact.
    Uses `List.contains` so non-membership at a literal index reduces by `rfl`. -/
def forgetLocals (written : List Nat) (known : Nat → Option CIL.Value) (index : Nat) :
    Option CIL.Value :=
  if written.contains index then none else known index

/-- Read back the checked bytes stored in a remembered non-narrow numeric local home. -/
theorem LocalSnapshots.read_numeric {memory : Memory} {slots : List LocalSlot}
    {known : Nat → Option CIL.Value}
    (snapshots : LocalSnapshots memory slots known)
    (index : Nat) (kind : CIL.LocalKind) (home : Reference)
    (value : CIL.Value) (number : Nat)
    (notNarrow : ∀ n, kind ≠ .narrow n)
    (remembered : known index = some value)
    (slot : slots[index]? = some (.bytes kind home))
    (fits : localNumber kind value = .ok number) :
    read memory home (localWidth kind) 1 = .ok (numberBytes number (localWidth kind)) := by
  obtain ⟨kind', home', stored, num', slot', fits', result', loaded⟩ :=
    snapshots index value remembered
  rw [slot] at slot'
  cases slot'
  have sameStored : stored = value := by
    cases kind with
    | narrow n => exact absurd rfl (notNarrow n)
    | _ => simpa [localResult] using result'
  subst sameStored
  rw [fits] at fits'
  cases fits'
  exact loaded

/-- Read back the exact bytes stored in a remembered aggregate local home. -/
theorem LocalSnapshots.read_aggregate {memory : Memory} {slots : List LocalSlot}
    {known : Nat → Option CIL.Value}
    (snapshots : LocalSnapshots memory slots known)
    (index : Nat) (width : Fin (2 ^ 64)) (home : Reference) (bytes : List (BitVec 8))
    (remembered : known index = some (.aggregate bytes))
    (slot : slots[index]? = some (.bytes (.aggregate width) home)) :
    read memory home width.val 1 = .ok bytes := by
  obtain ⟨kind', home', stored, num', slot', fits', result', loaded⟩ :=
    snapshots index (CIL.Value.aggregate bytes) remembered
  rw [slot] at slot'
  cases slot'
  have sameStored : stored = .aggregate bytes := by
    simpa [localResult] using result'
  subst sameStored
  simp only [localNumber, CIL.Value.hasUnspecified, Bool.false_eq_true, ite_false] at fits'
  split at fits'
  · rename_i hLen
    cases fits'
    have hBytes : numberBytes (byteNumber bytes) width.val = bytes := by
      rw [← hLen]
      exact numberBytes_byteNumber bytes
    simpa [localWidth, hBytes] using loaded
  · cases fits'

/-- Record a checked readback for one private home on top of snapshots already at `after`. -/
theorem LocalSnapshots.remember_at {after : Memory} {slots : List LocalSlot}
    {known : Nat → Option CIL.Value}
    (snapshots : LocalSnapshots after slots known)
    (index : Nat) (kind : CIL.LocalKind) (home : Reference) (stored : CIL.Value) (number : Nat)
    (slot : slots[index]? = some (.bytes kind home))
    (fits : localNumber kind stored = .ok number)
    (loaded : read after home (localWidth kind) 1 = .ok (numberBytes number (localWidth kind))) :
    LocalSnapshots after slots (rememberLocal known index (localResult kind stored)) := by
  intro other value specified
  by_cases same : other = index
  · subst same
    simp only [rememberLocal, ite_true, Option.some.injEq] at specified
    subst specified
    exact ⟨kind, home, stored, number, slot, fits, rfl, loaded⟩
  · simp only [rememberLocal, same, ite_false] at specified
    exact snapshots other value specified

/-- Record a checked readback for one aggregate private home on top of snapshots already at
    `after`. -/
theorem LocalSnapshots.remember_at_aggregate {after : Memory} {slots : List LocalSlot}
    {known : Nat → Option CIL.Value}
    (snapshots : LocalSnapshots after slots known)
    (index : Nat) (width : Fin (2 ^ 64)) (home : Reference) (bytes : List (BitVec 8))
    (slot : slots[index]? = some (.bytes (.aggregate width) home))
    (loaded : read after home width.val 1 = .ok bytes) :
    LocalSnapshots after slots (rememberLocal known index (.aggregate bytes)) := by
  have hLen : bytes.length = width.val := by rw [read_result_snapshot loaded]; simp
  have fits : localNumber (.aggregate width) (.aggregate bytes) = .ok (byteNumber bytes) := by
    simp [localNumber, CIL.Value.hasUnspecified, hLen]
  have loadedNum :
      read after home (localWidth (.aggregate width)) 1 =
        .ok (numberBytes (byteNumber bytes) (localWidth (.aggregate width))) := by
    simpa [localWidth, ← hLen, numberBytes_byteNumber] using loaded
  exact LocalSnapshots.remember_at snapshots index (.aggregate width) home
    (.aggregate bytes) (byteNumber bytes) slot fits loadedNum

/-- A confined call writing one private aggregate home replaces its snapshot with the checked
    readback bytes while preserving all snapshots apart from `footprint`. -/
theorem LocalSnapshots.after_helper_write_aggregate {before after : Memory}
    {slots : List LocalSlot} {known : Nat → Option CIL.Value}
    {footprint : List (Reference × Nat)}
    (snapshots : LocalSnapshots before slots known) (formed : before.WellFormed)
    (confined : Confined footprint before after)
    (index : Nat) (width : Fin (2 ^ 64)) (home : Reference) (bytes : List (BitVec 8))
    (slot : slots[index]? = some (.bytes (.aggregate width) home))
    (loaded : read after home width.val 1 = .ok bytes)
    (apart : ∀ other value otherKind otherHome, other ≠ index → known other = some value →
      slots[other]? = some (.bytes otherKind otherHome) →
      ∀ entry ∈ footprint, Apart otherHome (localWidth otherKind) entry) :
    LocalSnapshots after slots (rememberLocal known index (.aggregate bytes)) := by
  have hLen : bytes.length = width.val := by rw [read_result_snapshot loaded]; simp
  have fits : localNumber (.aggregate width) (.aggregate bytes) = .ok (byteNumber bytes) := by
    simp [localNumber, CIL.Value.hasUnspecified, hLen]
  have loadedNum :
      read after home (localWidth (.aggregate width)) 1 =
        .ok (numberBytes (byteNumber bytes) (localWidth (.aggregate width))) := by
    simpa [localWidth, ← hLen, numberBytes_byteNumber] using loaded
  exact LocalSnapshots.after_helper_write snapshots formed confined index (.aggregate width)
    home (.aggregate bytes) (byteNumber bytes) slot fits loadedNum apart

/-- Singleton-footprint aggregate helper write preserving all other snapshots via
    `WritableHomes.distinct`, avoiding per-call membership-elimination lambdas. -/
theorem LocalSnapshots.after_singleton_helper_write_aggregate {entered before after : Memory}
    {boundary fpWidth : Nat} {kinds slots} {known : Nat → Option CIL.Value}
    (snapshots : LocalSnapshots before slots known) (formed : before.WellFormed)
    (homes : WritableHomes entered boundary kinds slots)
    (index : Nat) (width : Fin (2 ^ 64)) (home : Reference)
    (confined : Confined [(home, fpWidth)] before after)
    (bytes : List (BitVec 8))
    (slot : slots[index]? = some (.bytes (.aggregate width) home))
    (loaded : read after home width.val 1 = .ok bytes) :
    LocalSnapshots after slots (rememberLocal known index (.aggregate bytes)) :=
  snapshots.after_helper_write_aggregate formed confined index width home bytes slot loaded
    (fun other _ otherKind otherHome diff _ otherSlot entry member => by
      have eqEntry := List.mem_singleton.mp member
      subst eqEntry
      exact Or.inl (homes.distinct other index otherKind (.aggregate width) otherHome home
        diff otherSlot slot))

#print axioms LocalSnapshots.after_singleton_helper_write_aggregate

/-- A confined call preserves every local snapshot whose slot index is not listed in `written`,
    provided every non-`written` home is apart from every entry of `footprint`. -/
theorem LocalSnapshots.after_confined_except {before after : Memory}
    {slots : List LocalSlot} {known : Nat → Option CIL.Value}
    {footprint : List (Reference × Nat)} (written : List Nat)
    (snapshots : LocalSnapshots before slots known) (formed : before.WellFormed)
    (confined : Confined footprint before after)
    (apart : ∀ other value otherKind otherHome, written.contains other = false →
      known other = some value → slots[other]? = some (.bytes otherKind otherHome) →
      ∀ entry ∈ footprint, Apart otherHome (localWidth otherKind) entry) :
    LocalSnapshots after slots (forgetLocals written known) := by
  intro other value specified
  cases hMem : written.contains other with
  | true =>
    simp only [forgetLocals, hMem, ite_true] at specified
    cases specified
  | false =>
    simp only [forgetLocals, hMem, Bool.false_eq_true, ite_false] at specified
    obtain ⟨kind, home, stored, number, slot, fits, result, loaded⟩ :=
      snapshots other value specified
    exact ⟨kind, home, stored, number, slot, fits, result,
      confined.read_apart formed loaded
        (apart other value kind home hMem specified slot)⟩

/-- An empty-footprint confined call preserves every local snapshot without altering `known`. -/
theorem LocalSnapshots.after_confined_nil {before after : Memory}
    {slots : List LocalSlot} {known : Nat → Option CIL.Value}
    (snapshots : LocalSnapshots before slots known) (formed : before.WellFormed)
    (confined : Confined [] before after) :
    LocalSnapshots after slots known := by
  intro other value specified
  obtain ⟨kind, home, stored, number, slot, fits, result, loaded⟩ :=
    snapshots other value specified
  exact ⟨kind, home, stored, number, slot, fits, result,
    confined.read_apart formed loaded (fun _ member => nomatch member)⟩

/-- A call confined to allocations at or above `boundary` keeps all memory below `boundary`
    unchanged when `boundary ≤ before.nextIdentity`. -/
theorem Confined.memoryBelow_of_above {footprint : List (Reference × Nat)} {before after : Memory}
    {boundary : Nat} (framed : Confined footprint before after)
    (within : boundary ≤ before.nextIdentity)
    (above : ∀ entry ∈ footprint, boundary ≤ entry.1.allocation) :
    MemoryBelow boundary before after := by
  have outside : ∀ id offset, id < boundary → Outside footprint id offset := by
    intro id offset bound entry member
    exact Or.inl (Nat.ne_of_lt (Nat.lt_of_lt_of_le bound (above entry member)))
  refine ⟨
    fun id bound => framed.allocations id (Nat.lt_of_lt_of_le bound within),
    fun id bound offset =>
      framed.cells id (Nat.lt_of_lt_of_le bound within) offset (outside id offset bound),
    fun id bound offset writing => ?_,
    fun id bound offset =>
      framed.slots id (Nat.lt_of_lt_of_le bound within) offset (outside id offset bound),
    fun id bound => framed.collections id (Nat.lt_of_lt_of_le bound within) (outside id 0 bound)⟩
  cases writing with
  | true => exact framed.writable id (Nat.lt_of_lt_of_le bound within) offset
  | false =>
    exact framed.readable id (Nat.lt_of_lt_of_le bound within) offset (outside id offset bound)

/-- Any confined call keeps every formed reference formed because `Confined` preserves every
    pre-existing allocation descriptor. -/
theorem Confined.form {footprint : List (Reference × Nat)} {before after : Memory}
    {r : Reference} (framed : Confined footprint before after) (formed : before.WellFormed)
    (valid : form before r = .ok r) : form after r = .ok r := by
  unfold CIL.Safety.form liveAllocation at valid ⊢
  cases hAlloc : before.allocations r.allocation with
  | none => simp [hAlloc, Bind.bind, Except.bind] at valid
  | some alloc =>
    have old : r.allocation < before.nextIdentity :=
      (formed.allocations r.allocation alloc hAlloc).1
    rw [framed.allocations r.allocation old]
    exact valid

/-- Pointer arithmetic that succeeds before a confined call gives the same reference after it,
    because both the base and the result are formed references that `Confined` keeps formed. -/
theorem Confined.add {footprint : List (Reference × Nat)} {before after : Memory}
    {r r' : Reference} {size : Nat} {offset : BitVec 64}
    (framed : Confined footprint before after) (formed : before.WellFormed)
    (added : CIL.Safety.add before r size offset = .ok r') :
    CIL.Safety.add after r size offset = .ok r' := by
  simp only [CIL.Safety.add, Bind.bind, Except.bind] at added ⊢
  cases first : CIL.Safety.form before r with
  | error e => simp [first] at added
  | ok r0 =>
    have same := form_returns_input _ _ _ first
    subst same
    rw [first] at added
    rw [framed.form formed first]
    have result := form_returns_input _ _ _ added
    subst result
    exact framed.form formed added

/-- Storing a formed mutable managed reference into a `.root` local slot updates that slot via
    `List.set` without modifying memory. -/
theorem step_stloc_root_address {body : CIL.Method} {pc index : Nat} {args stack : List Value}
    {frame : Frame} {memory : Memory} {previous : Option ManagedReference} {r : Reference}
    (slot : frame.locals[index]? = some (.root previous))
    (formed : form memory r = .ok r) :
    step body (.stloc index) pc args frame (.reference (.address r) :: stack) memory =
      .ok (.next (pc + 1) stack
        { frame with locals := frame.locals.set index (.root (some (.address r))) } memory) := by
  simp [step, storeLocal, formValue, checkedAt, slot, formed, Value.hasUnspecified,
    unspecifiedOperands, observerCount, Bind.bind, Except.bind, Pure.pure, Except.pure,
    Except.mapError]

/-- Storing a formed mutable managed reference into a `.readOnlyRoot` local slot updates that
    slot to `.root (some (.address r))` without modifying memory. -/
theorem step_stloc_root_from_readOnlyRoot_address {body : CIL.Method} {pc index : Nat}
    {args stack : List Value} {frame : Frame} {memory : Memory}
    {previous : ManagedReference} {r : Reference}
    (slot : frame.locals[index]? = some (.readOnlyRoot previous))
    (formed : form memory r = .ok r) :
    step body (.stloc index) pc args frame (.reference (.address r) :: stack) memory =
      .ok (.next (pc + 1) stack
        { frame with locals := frame.locals.set index (.root (some (.address r))) } memory) := by
  simp [step, storeLocal, formValue, checkedAt, slot, formed, Value.hasUnspecified,
    unspecifiedOperands, observerCount, Bind.bind, Except.bind, Pure.pure, Except.pure,
    Except.mapError]

/-- Storing a formed read-only managed reference into a `.root` local slot updates that slot to
    `.readOnlyRoot (.address r)` without modifying memory. -/
theorem step_stloc_readOnlyRoot_address {body : CIL.Method} {pc index : Nat}
    {args stack : List Value} {frame : Frame} {memory : Memory}
    {previous : Option ManagedReference} {r : Reference}
    (slot : frame.locals[index]? = some (.root previous))
    (formed : form memory r = .ok r) :
    step body (.stloc index) pc args frame (.readOnlyReference (.address r) :: stack) memory =
      .ok (.next (pc + 1) stack
        { frame with locals := frame.locals.set index (.readOnlyRoot (.address r)) } memory) := by
  simp [step, storeLocal, formValue, checkedAt, slot, formed, Value.hasUnspecified,
    unspecifiedOperands, observerCount, Bind.bind, Except.bind, Pure.pure, Except.pure,
    Except.mapError]

/-- Storing a formed read-only managed reference into a `.readOnlyRoot` local slot updates that
    slot without modifying memory. -/
theorem step_stloc_readOnlyRoot_from_readOnlyRoot_address {body : CIL.Method} {pc index : Nat}
    {args stack : List Value} {frame : Frame} {memory : Memory}
    {previous : ManagedReference} {r : Reference}
    (slot : frame.locals[index]? = some (.readOnlyRoot previous))
    (formed : form memory r = .ok r) :
    step body (.stloc index) pc args frame (.readOnlyReference (.address r) :: stack) memory =
      .ok (.next (pc + 1) stack
        { frame with locals := frame.locals.set index (.readOnlyRoot (.address r)) } memory) := by
  simp [step, storeLocal, formValue, checkedAt, slot, formed, Value.hasUnspecified,
    unspecifiedOperands, observerCount, Bind.bind, Except.bind, Pure.pure, Except.pure,
    Except.mapError]

/-- Storing a null managed reference into a `.root` local slot updates that slot without
    modifying memory. -/
theorem step_stloc_root_null {body : CIL.Method} {pc index : Nat} {args stack : List Value}
    {frame : Frame} {memory : Memory} {previous : Option ManagedReference}
    (slot : frame.locals[index]? = some (.root previous)) :
    step body (.stloc index) pc args frame (.reference .null :: stack) memory =
      .ok (.next (pc + 1) stack
        { frame with locals := frame.locals.set index (.root (some .null)) } memory) := by
  simp [step, storeLocal, formValue, slot, Value.hasUnspecified,
    unspecifiedOperands, observerCount, Bind.bind, Except.bind, Pure.pure, Except.pure]

/-- Loading a `.root (some (.address r))` local slot pushes `.reference (.address r)` once `r`
    is formed in `memory`. -/
theorem step_ldloc_root_address {body : CIL.Method} {pc index : Nat} {args stack : List Value}
    {frame : Frame} {memory : Memory} {r : Reference}
    (slot : frame.locals[index]? = some (.root (some (.address r))))
    (formed : form memory r = .ok r) :
    step body (.ldloc index) pc args frame stack memory =
      .ok (.next (pc + 1) (.reference (.address r) :: stack) frame memory) := by
  simp [step, loadLocal, formValue, checkedAt, slot, formed,
    unspecifiedOperands, observerCount, Bind.bind, Except.bind, Pure.pure, Except.pure,
    Except.mapError]

/-- Loading a `.readOnlyRoot (.address r)` local slot pushes `.readOnlyReference (.address r)`
    once `r` is formed in `memory`. -/
theorem step_ldloc_readOnlyRoot_address {body : CIL.Method} {pc index : Nat}
    {args stack : List Value} {frame : Frame} {memory : Memory} {r : Reference}
    (slot : frame.locals[index]? = some (.readOnlyRoot (.address r)))
    (formed : form memory r = .ok r) :
    step body (.ldloc index) pc args frame stack memory =
      .ok (.next (pc + 1) (.readOnlyReference (.address r) :: stack) frame memory) := by
  simp [step, loadLocal, formValue, checkedAt, slot, formed,
    unspecifiedOperands, observerCount, Bind.bind, Except.bind, Pure.pure, Except.pure,
    Except.mapError]

/-- Loading a `.root (some .null)` local slot pushes `.reference .null`. -/
theorem step_ldloc_root_null {body : CIL.Method} {pc index : Nat} {args stack : List Value}
    {frame : Frame} {memory : Memory}
    (slot : frame.locals[index]? = some (.root (some .null))) :
    step body (.ldloc index) pc args frame stack memory =
      .ok (.next (pc + 1) (.reference .null :: stack) frame memory) := by
  simp [step, loadLocal, formValue, slot,
    unspecifiedOperands, observerCount, Bind.bind, Except.bind, Pure.pure, Except.pure]

#print axioms LocalSnapshots.read_numeric
#print axioms LocalSnapshots.read_aggregate
#print axioms LocalSnapshots.remember_at
#print axioms LocalSnapshots.remember_at_aggregate
#print axioms LocalSnapshots.after_helper_write_aggregate
#print axioms LocalSnapshots.after_confined_except
#print axioms LocalSnapshots.after_confined_nil
#print axioms Confined.memoryBelow_of_above
#print axioms Confined.form
#print axioms Confined.add
#print axioms step_stloc_root_address
#print axioms step_stloc_root_from_readOnlyRoot_address
#print axioms step_stloc_readOnlyRoot_address
#print axioms step_stloc_readOnlyRoot_from_readOnlyRoot_address
#print axioms step_stloc_root_null
#print axioms step_ldloc_root_address
#print axioms step_ldloc_readOnlyRoot_address
#print axioms step_ldloc_root_null

/-- A helper may write one private home and the caller footprint. The home readback replaces
    its snapshot; other homes remain known only with full helper-footprint separation. -/
theorem LoopFrame.after_helper_write {footprint called : List (Reference × Nat)}
    {caller current after : Memory} {kinds : List CIL.LocalKind} {slots : List LocalSlot}
    {known : Nat → Option CIL.Value}
    (context : LoopFrame footprint caller current kinds slots known)
    (confined : Confined called current after) (formed : after.WellFormed)
    (index : Nat) (kind : CIL.LocalKind) (home : Reference) (stored : CIL.Value) (number : Nat)
    (slot : slots[index]? = some (.bytes kind home))
    (fits : localNumber kind stored = .ok number)
    (loaded : read after home (localWidth kind) 1 = .ok (numberBytes number (localWidth kind)))
    (covered : ∀ entry ∈ called,
      ∃ outer ∈ (home, localWidth kind) :: footprint, Within entry outer)
    (apart : ∀ other value otherKind otherHome, other ≠ index → known other = some value →
      slots[other]? = some (.bytes otherKind otherHome) →
      ∀ entry ∈ called, Apart otherHome (localWidth otherKind) entry) :
    LoopFrame footprint caller after kinds slots
      (rememberLocal known index (localResult kind stored)) := by
  have expanded := context.confined.widen (large := (home, localWidth kind) :: footprint)
    (fun entry member => List.mem_cons_of_mem _ member)
  have combined := expanded.trans (confined.widen_within covered)
  have callerConfined : Confined footprint caller after :=
    combined.forget_fresh (fresh := [(home, localWidth kind)]) (by
      intro entry member
      have same : entry = (home, localWidth kind) := List.mem_singleton.mp member
      subst entry
      exact context.homes.home_bound index kind home slot)
  exact ⟨callerConfined, formed, context.homes.after_confined confined context.wellFormed,
    context.snapshots.after_helper_write context.wellFormed confined index kind home stored
      number slot fits loaded apart⟩

#print axioms LoopFrame.after_helper_write

/-- A helper confined to one local home preserves every other home by the allocation evidence
    already held in the frame. No caller-input separation is required. -/
theorem LoopFrame.after_local_write {footprint : List (Reference × Nat)}
    {caller current after : Memory} {kinds : List CIL.LocalKind} {slots : List LocalSlot}
    {known : Nat → Option CIL.Value}
    (context : LoopFrame footprint caller current kinds slots known)
    (index : Nat) (kind : CIL.LocalKind) (home : Reference) (stored : CIL.Value) (number : Nat)
    (slot : slots[index]? = some (.bytes kind home))
    (confined : Confined [(home, localWidth kind)] current after) (formed : after.WellFormed)
    (fits : localNumber kind stored = .ok number)
    (loaded : read after home (localWidth kind) 1 = .ok (numberBytes number (localWidth kind))) :
    LoopFrame footprint caller after kinds slots
      (rememberLocal known index (localResult kind stored)) := by
  apply context.after_helper_write confined formed index kind home stored number slot fits loaded
  · intro entry member
    have same : entry = (home, localWidth kind) := List.mem_singleton.mp member
    subst entry
    exact ⟨(home, localWidth kind), List.mem_cons_self, rfl, Nat.le_refl _, Nat.le_refl _⟩
  · intro other value otherKind otherHome different _ otherSlot entry member
    have same : entry = (home, localWidth kind) := List.mem_singleton.mp member
    subst entry
    exact Or.inl (context.homes.distinct other index otherKind kind otherHome home
      different otherSlot slot)

#print axioms LoopFrame.after_local_write

/-- A fetched contract call updates a private home and carries its typed output and named
    preservation evidence into the caller proof. The helper is actually invoked. -/
theorem WP.local_call {Input Output : Type} {contract : MethodContract Input Output}
    {program : CIL.Program} {method pc callee : Nat} {body : CIL.Method}
    {operation : CIL.Instruction} {args stack rest : List Value} {frame : Frame}
    {footprint : List (Reference × Nat)} {caller current : Memory}
    {kinds : List CIL.LocalKind} {known : Nat → Option CIL.Value}
    {post : (Memory × List Value) → Prop}
    (context : LoopFrame footprint caller current kinds frame.locals known)
    (holds : contract.Holds program callee) (input : Input)
    (found : program[method]? = some body) (fetched : body.code[pc]? = some operation)
    (stepped : Safety.step body operation pc args frame stack current =
      .ok (.call callee (contract.args input) rest current))
    (permitted : contract.pre input current)
    (index : Nat) (kind : CIL.LocalKind) (home : Reference)
    (slot : frame.locals[index]? = some (.bytes kind home))
    (writes : contract.footprint input = [(home, localWidth kind)])
    (stored : Output → CIL.Value) (number : Output → Nat)
    (fits : ∀ output, localNumber kind (stored output) = .ok (number output))
    (readback : ∀ final output, contract.post input current final output →
      read final home (localWidth kind) 1 = .ok (numberBytes (number output) (localWidth kind)))
    (suffix : ∀ final output, CallResult contract program callee input current final output →
      LoopFrame footprint caller final kinds frame.locals
        (rememberLocal known index (localResult kind (stored output))) →
      WP (Execution (fun fuel => run program fuel method (pc + 1) args frame
        (contract.results output ++ rest) final)) post) :
    WP (Execution (fun fuel => run program fuel method pc args frame stack current))
      post := by
  apply WP.adequate.mpr
  apply run_call_of_contract holds input found fetched stepped rfl permitted
  intro final output result
  have invariants := result.frame_invariants found fetched stepped context.wellFormed
  have confined : Confined [(home, localWidth kind)] current final := writes ▸ result.framed
  apply WP.adequate.mp
  exact suffix final output result
    (context.after_local_write index kind home (stored output) (number output) slot confined
      invariants.formed (fits output) (readback final output result.post))

#print axioms WP.local_call

end CIL.Safety
