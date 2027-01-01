import Tests.WordFields
import CIL.Safety.CallingFields
import CIL.Safety.LocalSnapshotSteps
import CIL.Safety.EntryBinding

/-!
# Snapshot-aware checked execution tests

Numeric stores and loads compose through one snapshot fact, with abstract local homes and
caller memory. Missing authority remains a proof obligation.
-/

namespace Tests.LocalSnapshotSteps

open CIL.Safety

-- Distinct memory variables are separate, but a local abbreviation still names the same memory.
open Lean Meta in
run_meta do
  let memory := mkConst ``CIL.Safety.Memory
  withLocalDeclD `caller memory fun caller => withLocalDeclD `called memory fun called => do
    if (← cilStartsAt called caller) || !(← cilStartsAt caller caller) then
      throwError "the walk selected the wrong call memory"
    withLetDecl `alias memory caller fun alias => do
      unless (← cilStartsAt caller alias) && (← exprMemEq caller alias) do
        throwError "the walk rejected a let-bound memory alias"
    let enter := mkConst ``CIL.Safety.Memory.enterActivation
    let entered := mkApp enter caller
    let nested := mkApp enter entered
    unless peelActivations nested == (caller, 2) && !(← cilStartsAt entered nested) do
      throwError "the walk confused two activation depths"

/-- Store both inputs, read the vector, and return the stored int32. -/
@[cil_code] def storeBoth : CIL.Method := {
  code := [.ldarg 0, .stloc 0, .ldarg 1, .stloc 1, .ldloc 0, .pop, .ldloc 1, .ret]
  locals := [.v128 0, .i32 0], returnsValue := true }

/-- A single empty snapshot collection follows stores and reloads through the whole body. -/
theorem store_and_reload {entered memory : Memory} {frame : Frame} {boundary : Nat}
    {vectorHome intHome : Reference}
    (homes : WritableHomes entered boundary [.vector128, .word32] frame.locals)
    (formed : memory.WellFormed)
    (vectorSlot : frame.locals[0]? = some (.bytes .vector128 vectorHome))
    (intSlot : frame.locals[1]? = some (.bytes .word32 intHome))
    (vectorReady : access memory vectorHome 16 1 true = .ok ())
    (intReady : access memory intHome 4 1 true = .ok ())
    (vector : BitVec 128) (count : BitVec 32) :
    ∃ after, run [storeBoth] 9 0 0 [.scalar (.v128 vector), .scalar (.i32 count)]
      frame [] memory = .ok (after, [.scalar (.i32 count)]) := by
  have snapshots := LocalSnapshots.empty memory frame.locals
  cil_checked_steps (snapshots := snapshots) [vectorSlot, intSlot, vectorReady, intReady]

#print axioms store_and_reload

/-- Overwrite the vector after the int32 store, then reload both locals. -/
@[cil_code] def overwriteVector : CIL.Method := {
  code := [.ldarg 0, .stloc 0, .ldarg 1, .stloc 1, .ldarg 2, .stloc 0,
    .ldloc 1, .pop, .ldloc 0, .ret]
  locals := [.v128 0, .i32 0], returnsValue := true }

/-- A later store replaces the remembered vector while preserving the int32 snapshot. -/
theorem overwrite_and_reload {entered memory : Memory} {frame : Frame} {boundary : Nat}
    {vectorHome intHome : Reference}
    (homes : WritableHomes entered boundary [.vector128, .word32] frame.locals)
    (formed : memory.WellFormed)
    (vectorSlot : frame.locals[0]? = some (.bytes .vector128 vectorHome))
    (intSlot : frame.locals[1]? = some (.bytes .word32 intHome))
    (vectorReady : access memory vectorHome 16 1 true = .ok ())
    (intReady : access memory intHome 4 1 true = .ok ())
    (first last : BitVec 128) (count : BitVec 32) :
    ∃ after, run [overwriteVector] 11 0 0
      [.scalar (.v128 first), .scalar (.i32 count), .scalar (.v128 last)] frame [] memory =
        .ok (after, [.scalar (.v128 last)]) := by
  have snapshots := LocalSnapshots.empty memory frame.locals
  cil_checked_steps (snapshots := snapshots) [vectorSlot, intSlot, vectorReady, intReady]

#print axioms overwrite_and_reload

/-- Keep a 256-bit vector across stores and reloads of a 128-bit vector and an int32. -/
@[cil_code] def mixedVectors : CIL.Method := {
  code := [.ldarg 0, .stloc 0, .ldarg 1, .stloc 1, .ldarg 2, .stloc 2,
    .ldloc 1, .pop, .ldloc 2, .pop, .ldloc 0, .ret]
  locals := [.v256 0, .v128 0, .i32 0], returnsValue := true }

/-- Different vector widths share one snapshot invariant and preserve the full wide value. -/
theorem mixed_vector_widths {entered memory : Memory} {frame : Frame} {boundary : Nat}
    {wideHome vectorHome intHome : Reference}
    (homes : WritableHomes entered boundary [.vector256, .vector128, .word32] frame.locals)
    (formed : memory.WellFormed)
    (wideSlot : frame.locals[0]? = some (.bytes .vector256 wideHome))
    (vectorSlot : frame.locals[1]? = some (.bytes .vector128 vectorHome))
    (intSlot : frame.locals[2]? = some (.bytes .word32 intHome))
    (wideReady : access memory wideHome 32 1 true = .ok ())
    (vectorReady : access memory vectorHome 16 1 true = .ok ())
    (intReady : access memory intHome 4 1 true = .ok ())
    (wide : BitVec 256) (vector : BitVec 128) (count : BitVec 32) :
    ∃ after, run [mixedVectors] 13 0 0
      [.scalar (.v256 wide), .scalar (.v128 vector), .scalar (.i32 count)] frame [] memory =
        .ok (after, [.scalar (.v256 wide)]) := by
  have snapshots := LocalSnapshots.empty memory frame.locals
  cil_checked_steps (snapshots := snapshots)
    [wideSlot, vectorSlot, intSlot, wideReady, vectorReady, intReady]

#print axioms mixed_vector_widths

/-- A compiled signed-byte local, whose slot kind truncates its store and extends its load. -/
@[cil_code] def narrowLocal : CIL.Method := {
  code := [.ldarg 0, .stloc 0, .ldloc 0, .ret]
  locals := [.i32 0], localKinds := [.narrow .signed8], returnsValue := true }

/-- The snapshot remembers the truncated and extended value, not the original operand. -/
theorem narrow_round_trip {entered memory : Memory} {frame : Frame} {boundary : Nat}
    {home : Reference}
    (homes : WritableHomes entered boundary [.narrow .signed8] frame.locals)
    (formed : memory.WellFormed)
    (slot : frame.locals[0]? = some (.bytes (.narrow .signed8) home))
    (ready : access memory home 1 1 true = .ok ()) (bits : BitVec 32) :
    ∃ after, run [narrowLocal] 5 0 0 [.scalar (.i32 bits)] frame [] memory =
      .ok (after, [.scalar (.i32 ((bits.setWidth 8).signExtend 32))]) := by
  have snapshots := LocalSnapshots.empty memory frame.locals
  cil_checked_steps (snapshots := snapshots) [slot, ready]

#print axioms narrow_round_trip

/-- A homed int32 parameter that the body overwrites with the second argument and reads back. -/
@[cil_code] def homedArgument : CIL.Method := {
  code := [.ldarg 1, .starg 0, .ldarg 0, .ret]
  locals := [], parameterHomes := [(0, .word32)], returnsValue := true }

/-- A homed argument's store and load go through its home slot's snapshot, as `stloc` and
    `ldloc` of that slot do. -/
theorem homed_argument_round_trip {entered memory : Memory} {frame : Frame} {boundary : Nat}
    {home : Reference}
    (homes : WritableHomes entered boundary [.word32] frame.locals)
    (formed : memory.WellFormed)
    (slot : frame.locals[0]? = some (.bytes .word32 home))
    (ready : access memory home 4 1 true = .ok ()) (passed stored : BitVec 32) :
    ∃ after, run [homedArgument] 5 0 0 [.scalar (.i32 passed), .scalar (.i32 stored)] frame []
      memory = .ok (after, [.scalar (.i32 stored)]) := by
  have snapshots := LocalSnapshots.empty memory frame.locals
  cil_checked_steps (snapshots := snapshots) [slot, ready]

#print axioms homed_argument_round_trip

/-- An isolated store has no later argument or load obligations. -/
@[cil_code] def storeOnly : CIL.Method := {
  code := [.stloc 0, .ret], locals := [.v128 0], returnsValue := false }

/-- A snapshot collection grants no authority; adding exactly that authority permits the run. -/
theorem missing_authority {entered memory : Memory} {frame : Frame} {boundary : Nat}
    {vectorHome : Reference}
    (homes : WritableHomes entered boundary [.vector128] frame.locals)
    (formed : memory.WellFormed)
    (slot : frame.locals[0]? = some (.bytes .vector128 vectorHome))
    (vector : BitVec 128) :
    access memory vectorHome 16 1 true = .ok () →
      ∃ after, run [storeOnly] 3 0 0 [] frame [.scalar (.v128 vector)] memory =
        .ok (after, []) := by
  have snapshots := LocalSnapshots.empty memory frame.locals
  fail_if_success (cil_strict (
    have : ∃ after,
      run [storeOnly] 3 0 0 [] frame [.scalar (.v128 vector)] memory = .ok (after, []) := by
      solve | cil_checked_steps (snapshots := snapshots) [slot]))
  intro ready
  cil_checked_steps (snapshots := snapshots) [slot, ready]

#print axioms missing_authority

/-- Write authority cannot justify storing an int32 into a vector home. -/
theorem wrong_local_kind {entered memory : Memory} {frame : Frame} {boundary : Nat}
    {vectorHome : Reference}
    (homes : WritableHomes entered boundary [.vector128] frame.locals)
    (formed : memory.WellFormed)
    (slot : frame.locals[0]? = some (.bytes .vector128 vectorHome))
    (ready : access memory vectorHome 16 1 true = .ok ()) :
    ∃ after, run [storeOnly] 3 0 0 [] frame [.scalar (.v128 42)] memory = .ok (after, []) := by
  have snapshots := LocalSnapshots.empty memory frame.locals
  fail_if_success (cil_strict (
    have : ∃ after,
        run [storeOnly] 3 0 0 [] frame [.scalar (.i32 42)] memory = .ok (after, []) := by
      solve | cil_checked_steps (snapshots := snapshots) [slot, ready]))
  cil_checked_steps (snapshots := snapshots) [slot, ready]

#print axioms wrong_local_kind

/-- An isolated load returns exactly the remembered value. -/
@[cil_code] def loadOnly : CIL.Method := {
  code := [.ldloc 0, .ret], locals := [.v128 0], returnsValue := true }

/-- An empty collection cannot justify a load; a supplied snapshot permits the same run. -/
theorem unknown_load (memory : Memory) (frame : Frame) (vector : BitVec 128) :
    LocalSnapshots memory frame.locals (rememberLocal (fun _ => none) 0 (.v128 vector)) →
      ∃ after, run [loadOnly] 3 0 0 [] frame [] memory = .ok (after, [.scalar (.v128 vector)]) := by
  have snapshots := LocalSnapshots.empty memory frame.locals
  fail_if_success (cil_strict (
    have : ∃ after,
      run [loadOnly] 3 0 0 [] frame [] memory = .ok (after, [.scalar (.v128 vector)]) := by
      solve | cil_checked_steps (snapshots := snapshots) []))
  intro known
  cil_checked_steps (snapshots := known) []

#print axioms unknown_load

/-- Mixed private homes include a narrowed byte and a vector. -/
@[cil_code] def mixedHomes : CIL.Method := {
  code := [.ldarg 0, .stloc 0, .ldc_i4 0x1FF, .stloc 1,
    .ldarg 1, .stloc 2, .ldloc 2, .pop, .ldloc 1, .pop,
    .ldloc 0, .ret]
  locals := [.i64 0, .i32 0, .v128 0]
  localKinds := [.word64, .narrow .unsigned8, .vector128], returnsValue := true }

/-- Complete homes expose opaque slots on demand; private writes retain caller evidence. -/
theorem mixed_homes_wp (memory : Memory) (slots : List LocalSlot) (boundary : Nat)
    (homes : CompleteWritableHomes memory boundary mixedHomes.localKinds slots)
    (inputs outputs : List ArgumentView) (valid : ValidCall memory inputs outputs)
    (word : BitVec 64) (vector : BitVec 128) :
    WP (Execution (fun fuel => run [mixedHomes] fuel 0 0
      [.scalar (.i64 word), .scalar (.v128 vector)] ⟨0, slots, [], 0, []⟩ [] memory))
      (fun result => result.2 = [.scalar (.i64 word)] ∧ ValidCall result.1 inputs outputs ∧
        MemoryBelow boundary memory result.1 ∧
        AccessBelow memory.nextIdentity memory result.1) := by
  have formed := valid.wellFormed
  have preserved := MemoryBelow.refl boundary memory
  have authority := (MemoryBelow.refl memory.nextIdentity memory).accessBelow
  have snapshots := LocalSnapshots.empty memory slots
  cil_contract_steps (snapshots := snapshots) []
  exact ⟨rfl, by assumption, by assumption, by assumption⟩

#print axioms mixed_homes_wp

/-- Supplied stores retain their chosen memory and can stop before the next instruction. -/
theorem supplied_store_until (before after : Memory) (frame : Frame) (vector : BitVec 128)
    (stored : step storeOnly (.stloc 0) 0 [] frame [.scalar (.v128 vector)] before =
      .ok (.next 1 [] frame after))
    (_snapshots : LocalSnapshots before frame.locals (fun _ => none))
    (continuation : WP (Execution (fun fuel => run [storeOnly] fuel 0 1 [] frame [] after))
      (fun result => result.1 = leaveFrame frame after ∧ result.2 = [])) :
    WP (Execution (fun fuel => run [storeOnly] fuel 0 0 [] frame
      [.scalar (.v128 vector)] before))
      (fun result => result.1 = leaveFrame frame after ∧ result.2 = []) := by
  cil_contract_steps (snapshots := _snapshots) [stored] until continuation

#print axioms supplied_store_until

/-- Reduced literal operands match quantified checked stores without changing their memory. -/
theorem constructor_supplied_store (before after : Memory) (frame : Frame)
    (stored : ∀ (pc : Nat) (args rest : List Value),
      step narrowLocal (.stloc 0) pc args frame (.scalar (.i32 0) :: rest) before =
        .ok (.next (pc + 1) rest frame after))
    (continuation : WP (Execution (fun fuel => run [narrowLocal] fuel 0 2 [] frame [] after))
      (fun result => result.1 = leaveFrame frame after)) :
    WP (Execution (fun fuel => run [narrowLocal] fuel 0 1 [] frame
      [.scalar (.i32 {toFin := Fin.ofNat (2 ^ 32) 0})] before))
      (fun result => result.1 = leaveFrame frame after) := by
  cil_contract_steps [stored] until continuation

#print axioms constructor_supplied_store

/-- A named instruction exposes the same local lookup as a literal opcode. -/
def rememberedLoad : CIL.Instruction := .ldloc 0

/-- Named generated instructions still consume the exact current snapshot. -/
theorem named_snapshot_load (memory : Memory) (frame : Frame) (bits : BitVec 32)
    (known : LocalSnapshots memory frame.locals (rememberLocal (fun _ => none) 0 (.i32 bits)))
    (body : CIL.Method) (program : CIL.Program) (method : Nat)
    (found : program[method]? = some body)
    (instruction : body.code[0]? = some rememberedLoad)
    (continuation : WP (Execution (fun fuel =>
      run program fuel method 1 [] frame [.scalar (.i32 bits)] memory)) (fun _ => True)) :
    WP (Execution (fun fuel => run program fuel method 0 [] frame [] memory))
      (fun _ => True) := by
  cil_contract_steps (snapshots := known) [found, instruction] until continuation

#print axioms named_snapshot_load

/-- A template body can remain named while its instruction lookup computes by reflexivity. -/
def rememberedBody : CIL.Method := narrowLocal

/-- Computed code lookups determine the opcode before snapshot premises are inspected. -/
theorem computed_snapshot_load (memory : Memory) (frame : Frame) (bits : BitVec 32)
    (known : LocalSnapshots memory frame.locals (rememberLocal (fun _ => none) 0 (.i32 bits)))
    (program : CIL.Program) (method : Nat) (found : program[method]? = some rememberedBody)
    (continuation : WP (Execution (fun fuel =>
      run program fuel method 3 [] frame [.scalar (.i32 bits)] memory)) (fun _ => True)) :
    WP (Execution (fun fuel => run program fuel method 2 [] frame [] memory))
      (fun _ => True) := by
  cil_contract_steps (snapshots := known) [found] until continuation

#print axioms computed_snapshot_load

/-- A finite remembered range can start at a symbolic local index. -/
def rangedValues (base : Nat) (words : Fin 4 → BitVec 64) : Nat → Option CIL.Value :=
  fun index => if ready : base ≤ index ∧ index - base < 4 then
    some (.i64 (words ⟨index - base, ready.2⟩)) else none

/-- Indexed snapshot lookups simplify the offset while retaining the symbolic limb value. -/
theorem symbolic_snapshot_index (memory : Memory) (frame : Frame) (base : Nat)
    (words : Fin 4 → BitVec 64)
    (known : LocalSnapshots memory frame.locals (rangedValues base words))
    (body : CIL.Method) (program : CIL.Program) (method : Nat)
    (found : program[method]? = some body)
    (instruction : body.code[0]? = some (.ldloc (base + 1)))
    (continuation : WP (Execution (fun fuel =>
      run program fuel method 1 [] frame [.scalar (.i64 (words 1))] memory)) (fun _ => True)) :
    WP (Execution (fun fuel => run program fuel method 0 [] frame [] memory))
      (fun _ => True) := by
  cil_contract_steps (snapshots := known) [found, instruction, rangedValues] until continuation

#print axioms symbolic_snapshot_index

/-- An empty snapshot collection grants neither a readable value nor permission to write. -/
theorem wp_unknown_load (memory : Memory) (frame : Frame) (vector : BitVec 128)
    (known : LocalSnapshots memory frame.locals
      (rememberLocal (fun _ => none) 0 (.v128 vector))) :
    WP (Execution (fun fuel => run [loadOnly] fuel 0 0 [] frame [] memory))
      (fun result => result.2 = [.scalar (.v128 vector)]) := by
  have snapshots := LocalSnapshots.empty memory frame.locals
  fail_if_success (clear known; cil_contract_steps (snapshots := snapshots) [])
  cil_contract_steps (snapshots := known) []
  rfl

#print axioms wp_unknown_load

/-- Complete byte homes are still required when the physical slot list is opaque. -/
theorem wp_missing_authority (memory : Memory) (frame : Frame) (vector : BitVec 128)
    (formed : memory.WellFormed)
    (homes : CompleteWritableHomes memory 0 [.vector128] frame.locals) :
    WP (Execution (fun fuel => run [storeOnly] fuel 0 0 [] frame
      [.scalar (.v128 vector)] memory)) (fun result => result.2 = []) := by
  have snapshots := LocalSnapshots.empty memory frame.locals
  fail_if_success (clear homes; cil_contract_steps (snapshots := snapshots) [])
  cil_contract_steps (snapshots := snapshots) []
  rfl

#print axioms wp_missing_authority

/-- Initialized numeric homes also supply opaque slots, and byte loads retain signed extension. -/
theorem numeric_narrow_wp (memory : Memory) (frame : Frame) (bits : BitVec 32)
    (homes : NumericHomes memory 0 [⟨.narrow .signed8, .i32 0, 0, rfl⟩] frame.locals)
    (formed : memory.WellFormed) :
    WP (Execution (fun fuel => run [narrowLocal] fuel 0 0 [.scalar (.i32 bits)]
      frame [] memory))
      (fun result => result.2 = [.scalar (.i32 ((bits.setWidth 8).signExtend 32))]) := by
  have snapshots := LocalSnapshots.empty memory frame.locals
  cil_contract_steps (snapshots := snapshots) []
  rfl

#print axioms numeric_narrow_wp

/-- Homes stated at the frame's entry memory justify stores at a later memory that retains
    its access; each store advances that evidence, so the walk crosses every store. -/
theorem entry_homes_wp (entered memory : Memory) (slots : List LocalSlot) (boundary : Nat)
    (homes : CompleteWritableHomes entered boundary mixedHomes.localKinds slots)
    (enteredFormed : entered.WellFormed) (formed : memory.WellFormed)
    (retained : AccessBelow entered.nextIdentity entered memory)
    (word : BitVec 64) (vector : BitVec 128) :
    WP (Execution (fun fuel => run [mixedHomes] fuel 0 0
      [.scalar (.i64 word), .scalar (.v128 vector)] ⟨0, slots, [], 0, []⟩ [] memory))
      (fun result => result.2 = [.scalar (.i64 word)] ∧
        AccessBelow entered.nextIdentity entered result.1 ∧
        MemoryBelow boundary memory result.1) := by
  have preserved := MemoryBelow.refl boundary memory
  have snapshots := LocalSnapshots.empty memory slots
  cil_contract_steps (snapshots := snapshots) []
  exact ⟨rfl, retained, preserved⟩

#print axioms entry_homes_wp

/-- Entry homes grant nothing at a later memory without evidence that it retains their
    access; a `MemoryBelow` link supplies that evidence as well as `AccessBelow` does. -/
theorem entry_homes_need_retained_access (entered memory : Memory) (frame : Frame)
    (vector : BitVec 128) (homes : CompleteWritableHomes entered 0 [.vector128] frame.locals)
    (enteredFormed : entered.WellFormed) (formed : memory.WellFormed)
    (preserved : MemoryBelow entered.nextIdentity entered memory) :
    WP (Execution (fun fuel => run [storeOnly] fuel 0 0 [] frame
      [.scalar (.v128 vector)] memory)) (fun result => result.2 = []) := by
  have snapshots := LocalSnapshots.empty memory frame.locals
  fail_if_success (clear preserved; cil_contract_steps (snapshots := snapshots) [])
  fail_if_success (clear enteredFormed; cil_contract_steps (snapshots := snapshots) [])
  cil_contract_steps (snapshots := snapshots) []
  rfl

#print axioms entry_homes_need_retained_access

/-- A reference local precedes the numeric local the method stores and reloads. -/
@[cil_code] def rootedHomes : CIL.Method := {
  code := [.ldarg 0, .stloc 1, .ldloc 1, .ret]
  locals := [.i64 0, .i64 0], localKinds := [.reference, .word64], returnsValue := true }

/-- Numeric homes that cover the locals after a leading root slot justify a store past it:
    the home is found at the shifted index and the root takes part in no numeric write. -/
theorem rooted_homes_wp (entered memory : Memory) (frame : Frame)
    (root : Option ManagedReference) (slots : List LocalSlot) (boundary : Nat)
    (layout : frame.locals = .root root :: slots)
    (homes : NumericHomes entered boundary [⟨.word64, .i64 0, 0, rfl⟩] slots)
    (enteredFormed : entered.WellFormed) (formed : memory.WellFormed)
    (retained : AccessBelow entered.nextIdentity entered memory) (word : BitVec 64) :
    WP (Execution (fun fuel => run [rootedHomes] fuel 0 0 [.scalar (.i64 word)] frame []
      memory)) (fun result => result.2 = [.scalar (.i64 word)]) := by
  have snapshots := LocalSnapshots.empty memory frame.locals
  cil_contract_steps (snapshots := snapshots) []
  rfl

#print axioms rooted_homes_wp

/-- An opaque leading slot may be a byte home that a numeric store aliases, so it is skipped
    only once the context shows that it is not one. -/
theorem opaque_leading_slot (entered : Memory) (frame : Frame) (leading : LocalSlot)
    (slots : List LocalSlot) (boundary : Nat) (layout : frame.locals = leading :: slots)
    (homes : NumericHomes entered boundary [⟨.word64, .i64 0, 0, rfl⟩] slots)
    (formed : entered.WellFormed) (word : BitVec 64) :
    (∀ stored reference, leading ≠ .bytes stored reference) →
      WP (Execution (fun fuel => run [rootedHomes] fuel 0 1 [.scalar (.i64 word)] frame
        [.scalar (.i64 word)] entered)) (fun result => result.2 = [.scalar (.i64 word)]) := by
  have snapshots := LocalSnapshots.empty entered frame.locals
  fail_if_success (cil_strict (
    have : WP (Execution (fun fuel => run [rootedHomes] fuel 0 1 [.scalar (.i64 word)] frame
        [.scalar (.i64 word)] entered)) (fun result => result.2 = [.scalar (.i64 word)]) := by
      solve | (cil_contract_steps (snapshots := snapshots) []; rfl)))
  intro notHome
  cil_contract_steps (snapshots := snapshots) []
  rfl

#print axioms opaque_leading_slot

/-- Homes over an opaque list of numeric specs give a local's kind from a supplied fact about
    the spec at its index, since the lookup in `numericKinds specs` does not compute. -/
theorem opaque_specs_wp (entered memory : Memory) (frame : Frame)
    (root : Option ManagedReference) (slots : List LocalSlot) (boundary : Nat)
    (specs : List NumericLocalSpec) (layout : frame.locals = .root root :: slots)
    (homes : NumericHomes entered boundary specs slots)
    (specified : specs[0]? = some ⟨.word64, .i64 0, 0, rfl⟩)
    (enteredFormed : entered.WellFormed) (formed : memory.WellFormed)
    (retained : AccessBelow entered.nextIdentity entered memory) (word : BitVec 64) :
    WP (Execution (fun fuel => run [rootedHomes] fuel 0 0 [.scalar (.i64 word)] frame []
      memory)) (fun result => result.2 = [.scalar (.i64 word)]) := by
  have snapshots := LocalSnapshots.empty memory frame.locals
  fail_if_success (cil_contract_steps (snapshots := snapshots) []; rfl)
  cil_contract_steps (snapshots := snapshots) [specified]
  rfl

#print axioms opaque_specs_wp

/-- The fact may state the kind itself, at homes that are the frame's own locals. -/
theorem opaque_kinds_wp (memory : Memory) (frame : Frame) (boundary : Nat)
    (specs : List NumericLocalSpec) (homes : NumericHomes memory boundary specs frame.locals)
    (specified : (numericKinds specs)[1]? = some .word64) (formed : memory.WellFormed)
    (word : BitVec 64) :
    WP (Execution (fun fuel => run [rootedHomes] fuel 0 0 [.scalar (.i64 word)] frame []
      memory)) (fun result => result.2 = [.scalar (.i64 word)]) := by
  have snapshots := LocalSnapshots.empty memory frame.locals
  fail_if_success (cil_contract_steps (snapshots := snapshots) []; rfl)
  cil_contract_steps (snapshots := snapshots) [specified]
  rfl

#print axioms opaque_kinds_wp
/-- Store an argument in the local three past a base and reload it. -/
@[cil_code] def basedLocal (base : Nat) : CIL.Method := {
  code := [.ldarg 0, .stloc (base + 3), .ldloc (base + 3), .ret]
  locals := [], returnsValue := true }

/-- A block stated at a symbolic local base stores and reloads through entry homes, given the
    kind at exactly that index term; without the fact the walk stops at the store. -/
theorem symbolic_home_wp (entered memory : Memory) (frame : Frame) (boundary base : Nat)
    (kinds : List CIL.LocalKind)
    (homes : CompleteWritableHomes entered boundary kinds frame.locals)
    (specified : kinds[base + 3]? = some .word64)
    (enteredFormed : entered.WellFormed) (formed : memory.WellFormed)
    (retained : AccessBelow entered.nextIdentity entered memory) (word : BitVec 64) :
    WP (Execution (fun fuel => run [basedLocal base] fuel 0 0 [.scalar (.i64 word)] frame []
      memory)) (fun result => result.2 = [.scalar (.i64 word)]) := by
  have snapshots := LocalSnapshots.empty memory frame.locals
  fail_if_success (cil_contract_steps (snapshots := snapshots) []; rfl)
  cil_contract_steps (snapshots := snapshots) [specified]
  rfl

#print axioms symbolic_home_wp

/-- The same block steps when the homes are stated at the memory the store runs in. -/
theorem symbolic_current_home_wp (memory : Memory) (frame : Frame) (boundary base : Nat)
    (kinds : List CIL.LocalKind)
    (homes : CompleteWritableHomes memory boundary kinds frame.locals)
    (specified : kinds[base + 3]? = some .word64) (formed : memory.WellFormed)
    (word : BitVec 64) :
    WP (Execution (fun fuel => run [basedLocal base] fuel 0 0 [.scalar (.i64 word)] frame []
      memory)) (fun result => result.2 = [.scalar (.i64 word)]) := by
  have snapshots := LocalSnapshots.empty memory frame.locals
  cil_contract_steps (snapshots := snapshots) [specified]
  rfl

#print axioms symbolic_current_home_wp
/-- Store a vector and reload it. -/
@[cil_code] def storeReload : CIL.Method := {
  code := [.stloc 0, .ldloc 0, .ret], locals := [.v128 0], returnsValue := true }

/-- A supplied store keeps its chosen memory and the snapshots follow it there, so the reload
    after it reads the stored value in the same walk. -/
theorem supplied_store_reload (before after : Memory) (frame : Frame) (boundary : Nat)
    (home : Reference) (vector : BitVec 128)
    (homes : WritableHomes before boundary [.vector128] frame.locals)
    (formed : before.WellFormed)
    (slot : frame.locals[0]? = some (.bytes .vector128 home))
    (ready : access before home 16 1 true = .ok ())
    (supplied : step storeReload (.stloc 0) 0 [] frame [.scalar (.v128 vector)] before =
      .ok (.next 1 [] frame after)) :
    WP (Execution (fun fuel => run [storeReload] fuel 0 0 [] frame
      [.scalar (.v128 vector)] before))
      (fun result => result.1 = leaveFrame frame after ∧
        result.2 = [.scalar (.v128 vector)]) := by
  have snapshots := LocalSnapshots.empty before frame.locals
  cil_contract_steps (snapshots := snapshots) [supplied, slot, ready]
  -- The snapshots and the write are stated at the supplied memory under their own names.
  have _remembered : LocalSnapshots after frame.locals
      (rememberLocal (fun _ => none) 0 (.v128 vector)) := localSnapshots
  have _written : write before home (numberBytes vector.toNat 16) 1 = .ok after := localWrite
  exact ⟨rfl, rfl⟩

#print axioms supplied_store_reload

/-- Store a word and return. -/
@[cil_code] def wordStore : CIL.Method := {
  code := [.ldarg 0, .stloc 0, .ret], locals := [.i64 0], localKinds := [.word64]
  returnsValue := false }

/-- A store names its memory and evidence, and restates the caller's reads and buffers below
    the homes' boundary at that memory under their own names, so a caller's state is rebuilt
    once after the walk. A read not shown below the boundary is left at the old memory. -/
theorem store_evidence (memory : Memory) (slots : List LocalSlot) (boundary : Nat)
    (homes : CompleteWritableHomes memory boundary [.word64] slots) (formed : memory.WellFormed)
    (caller other : Reference) (old : caller.allocation < boundary)
    (bytes unknown : List (BitVec 8)) (kept : read memory caller 8 1 = .ok bytes)
    (unrelated : read memory other 8 1 = .ok unknown) (room : Writable memory caller 8 0 2)
    (word : BitVec 64) :
    WP (Execution (fun fuel => run [wordStore] fuel 0 0 [.scalar (.i64 word)]
      ⟨0, slots, [], 0, []⟩ [] memory))
      (fun result => result.2 = [] ∧ read result.1 caller 8 1 = .ok bytes ∧
        Writable result.1 caller 8 0 2 ∧ result.1.WellFormed ∧
        MemoryBelow boundary memory result.1 ∧
        ∃ home, write memory home (numberBytes word.toNat 8) 1 = .ok result.1) := by
  have snapshots := LocalSnapshots.empty memory slots
  cil_contract_steps (snapshots := snapshots) []
  have _stale : read memory other 8 1 = .ok unknown := unrelated
  have _remembered : LocalSnapshots storedLocal slots
      (rememberLocal (fun _ => none) 0 (.i64 word)) := localSnapshots
  exact ⟨rfl, kept, room, localFormed, localBelow, _, localWrite⟩

#print axioms store_evidence

/-- A two-word argument range. -/
def pair (reference : Reference) : ArgumentView := ⟨reference, 16⟩

/-- Store an argument, then read caller data after each store: an input word, the output
    reference, and two caller limbs. -/
@[cil_code] def callerReads : CIL.Method := {
  environment := Tests.WordFields.pairEnvironment
  code := [.ldarg 0, .stloc 0,
    .ldarg 1, .ldfld Tests.WordFields.high, .stloc 1,
    .ldarg 2, .pop,
    .ldarg 3, .ldind .i8, .stloc 0,
    .ldarg 4, .ldind .i8, .pop,
    .ldloc 1, .ldloc 0, .add, .ret]
  locals := [.i64 0, .i64 0], localKinds := [.word64, .word64], returnsValue := true }

/-- A caller limb whose facts are projections, which no hypothesis name carries. -/
structure Limb (memory : Memory) (reference : Reference) (word : CIL.W64) : Prop where
  formed : form memory reference = .ok reference
  loaded : read memory reference 8 1 = .ok (numberBytes word.toNat 8)

/-- After each store the walk prepares its facts at the store's memory: the carried
    `ValidCall` forms the argument references and reads the input word there, and the
    supplied reads and formed references below the boundary follow, by name or as terms. A
    fact not shown below the boundary stays at the entry memory and the walk stops. -/
theorem caller_reads_after_stores (memory : Memory) (slots : List LocalSlot) (boundary : Nat)
    (homes : CompleteWritableHomes memory boundary [.word64, .word64] slots)
    (input output limb other : Reference)
    (valid : ValidCall memory [pair input] [pair output])
    (inputOld : (pair input).reference.allocation < boundary)
    (limbOld : limb.allocation < boundary) (otherOld : other.allocation < boundary)
    (first second word : CIL.W64)
    (limbFormed : form memory limb = .ok limb)
    (limbLoaded : read memory limb 8 1 = .ok (numberBytes first.toNat 8))
    (limbs : Limb memory other second) :
    WP (Execution (fun fuel => run [callerReads] fuel 0 0
      [.scalar (.i64 word), .reference (.address input), .reference (.address output),
        .reference (.address limb), .reference (.address other)]
      ⟨0, slots, [], 0, []⟩ [] memory))
      (fun result => result.2 = [.scalar (.i64 ((pair input).word memory 8 + first))]) := by
  have formed := valid.wellFormed
  have snapshots := LocalSnapshots.empty memory slots
  fail_if_success (
    clear otherOld
    cil_contract_steps (snapshots := snapshots)
      [limbFormed, limbLoaded, limbs.formed, limbs.loaded]
    rw [← ArgumentView.word_below localBelow (pair input) inputOld]
    rfl)
  cil_contract_steps (snapshots := snapshots)
    [limbFormed, limbLoaded, limbs.formed, limbs.loaded]
  -- The input word was loaded after the first store, at the memory it produced.
  rw [← ArgumentView.word_below localBelow (pair input) inputOld]
  rfl

#print axioms caller_reads_after_stores

/-- A counted walk stops after its last step, a store here, with that store's evidence named,
    and a second walk resumes from those snapshots. -/
theorem counted_walk (memory : Memory) (slots : List LocalSlot) (boundary : Nat)
    (homes : CompleteWritableHomes memory boundary mixedHomes.localKinds slots)
    (formed : memory.WellFormed) (word : BitVec 64) (vector : BitVec 128) :
    WP (Execution (fun fuel => run [mixedHomes] fuel 0 0
      [.scalar (.i64 word), .scalar (.v128 vector)] ⟨0, slots, [], 0, []⟩ [] memory))
      (fun result => result.2 = [.scalar (.i64 word)]) := by
  have snapshots := LocalSnapshots.empty memory slots
  cil_contract_steps (snapshots := snapshots) 2 []
  have _remembered : LocalSnapshots storedLocal slots
      (rememberLocal (fun _ => none) 0 (.i64 word)) := localSnapshots
  -- The walk took no third step, so no second store has named its memory.
  fail_if_success (have _second := localSnapshots_1)
  cil_contract_steps (snapshots := localSnapshots) []
  rfl

#print axioms counted_walk

/-- Store a word and reload it. -/
@[cil_code] def reloadWord : CIL.Method := {
  code := [.ldarg 0, .stloc 0, .ldloc 0, .ret], locals := [.i64 0], localKinds := [.word64]
  returnsValue := true }

/-- The same store and reload after a leading `nop`. -/
@[cil_code] def paddedReloadWord : CIL.Method := {
  code := [.nop, .ldarg 0, .stloc 0, .ldloc 0, .ret], locals := [.i64 0]
  localKinds := [.word64], returnsValue := true }

/-- One proof covers two bodies: the body is a variable until the case split, so the homes are
    derived once before it by an untyped `have`, whose declared type is an assigned
    metavariable. The walk reads that type without an internal error, which Lean prints
    outside the messages `#guard_msgs` sees and which fails the build of this library. -/
theorem generic_body_walk (program : CIL.Program) (method : Nat) (body : CIL.Method)
    (variant : body = reloadWord ∨ body = paddedReloadWord)
    (found : program[method]? = some body) (memory : Memory) (frame : Frame) (boundary : Nat)
    (numeric : NumericHomes memory boundary [⟨.word64, .i64 0, 0, rfl⟩] frame.locals)
    (formed : memory.WellFormed) (word : BitVec 64) :
    WP (Execution (fun fuel => run program fuel method 0 [.scalar (.i64 word)] frame []
      memory)) (fun result => result.2 = [.scalar (.i64 word)]) := by
  have homes := NumericHomes.complete numeric
  have snapshots := LocalSnapshots.empty memory frame.locals
  rcases variant with rfl | rfl
  all_goals
    cil_contract_steps (snapshots := snapshots) [found]
    rfl

#print axioms generic_body_walk

/-- Homes derived by an untyped `have` justify the store on their own, once the numeric homes
    they came from are no longer in the context. -/
theorem derived_homes_walk (program : CIL.Program) (method : Nat)
    (found : program[method]? = some reloadWord) (memory : Memory) (frame : Frame)
    (boundary : Nat)
    (numeric : NumericHomes memory boundary [⟨.word64, .i64 0, 0, rfl⟩] frame.locals)
    (formed : memory.WellFormed) (word : BitVec 64) :
    WP (Execution (fun fuel => run program fuel method 0 [.scalar (.i64 word)] frame []
      memory)) (fun result => result.2 = [.scalar (.i64 word)]) := by
  have homes := NumericHomes.complete numeric
  have snapshots := LocalSnapshots.empty memory frame.locals
  clear numeric
  cil_contract_steps (snapshots := snapshots) [found]
  rfl

#print axioms derived_homes_walk

/-- Three stores, the second one after a step that changes memory without a store. -/
@[cil_code] def storesAroundChange : CIL.Method := {
  code := [.ldarg 0, .stloc 0, .ldarg 1, .stloc 0, .ldarg 0, .stloc 0, .ret],
  locals := [.i64 0], localKinds := [.word64], returnsValue := false }

/-- A store after a step that changes memory without a store, and one more after it, find the
    homes' access through the link the user states between the memories: the walk restates a
    chain that starts at the memory the homes were last stated at, though a store made it. -/
theorem stores_across_a_memory_change (memory : Memory) (slots : List LocalSlot)
    (boundary : Nat)
    (homes : CompleteWritableHomes memory boundary storesAroundChange.localKinds slots)
    (inputs outputs : List ArgumentView) (valid : ValidCall memory inputs outputs)
    (first second : BitVec 64) (bump : Memory → Memory)
    (change : ∀ current, step storesAroundChange (.ldarg 1) 2
      [.scalar (.i64 first), .scalar (.i64 second)] ⟨0, slots, [], 0, []⟩ [] current =
        .ok (.next 3 [.scalar (.i64 second)] ⟨0, slots, [], 0, []⟩ (bump current)))
    (bumpFormed : ∀ current, current.WellFormed → (bump current).WellFormed)
    (bumpBelow : ∀ current, AccessBelow current.nextIdentity current (bump current))
    (bumpSnapshots : ∀ current known, LocalSnapshots current slots known →
      LocalSnapshots (bump current) slots known) :
    WP (Execution (fun fuel => run [storesAroundChange] fuel 0 0
      [.scalar (.i64 first), .scalar (.i64 second)] ⟨0, slots, [], 0, []⟩ [] memory))
      (fun _ => True) := by
  have formed := valid.wellFormed
  have preserved := MemoryBelow.refl boundary memory
  have authority := (MemoryBelow.refl memory.nextIdentity memory).accessBelow
  have snapshots := LocalSnapshots.empty memory slots
  cil_contract_steps (snapshots := snapshots) 2 []
  have changedSnapshots := bumpSnapshots storedLocal _ localSnapshots
  have link := bumpBelow storedLocal
  have changedFormed := bumpFormed storedLocal localFormed
  cil_contract_steps (snapshots := changedSnapshots) [change]
  trivial

#print axioms stores_across_a_memory_change

open Lean Elab Tactic Meta in
/-- How many non-`let` hypotheses of the context state a predicate with this head. -/
def hypothesesWith (head : Name) : TacticM Nat := withMainContext do
  return (← getLCtx).foldl (init := 0) fun count declaration =>
    if !declaration.isImplementationDetail && !declaration.isLet &&
        declaration.type.isAppOf head then
      count + 1
    else count

/-- Two stores into one numeric local. -/
@[cil_code] def twoStores : CIL.Method := {
  code := [.ldarg 0, .stloc 0, .ldarg 1, .stloc 0, .ret],
  locals := [.i64 0], localKinds := [.word64], returnsValue := false }

open Lean Elab Tactic Meta in
/-- A walk of two stores leaves the caller's facts at the entry memory in scope next to their
    restatement at the last memory, one restatement and no more, and each store's own evidence
    under its names. -/
theorem entry_facts_stay (memory : Memory) (slots : List LocalSlot) (boundary : Nat)
    (homes : CompleteWritableHomes memory boundary twoStores.localKinds slots)
    (inputs outputs : List ArgumentView) (valid : ValidCall memory inputs outputs)
    (first second : BitVec 64) :
    WP (Execution (fun fuel => run [twoStores] fuel 0 0
      [.scalar (.i64 first), .scalar (.i64 second)] ⟨0, slots, [], 0, []⟩ [] memory))
      (fun _ => True) := by
  have formed := valid.wellFormed
  have preserved := MemoryBelow.refl boundary memory
  have authority := (MemoryBelow.refl memory.nextIdentity memory).accessBelow
  have snapshots := LocalSnapshots.empty memory slots
  cil_contract_steps (snapshots := snapshots) []
  run_tac do
    for (head, expected) in [(``ValidCall, 2), (``CompleteWritableHomes, 2)] do
      let found ← hypothesesWith head
      unless found == expected do
        throwError "expected {expected} hypotheses about {head}, found {found}"
    withMainContext do
      for name in [`storedLocal, `storingLocal, `localSnapshots, `localFormed, `localBelow,
          `localAccess, `localWrite, `storedLocal_1, `storingLocal_1, `localSnapshots_1,
          `localFormed_1, `localBelow_1, `localAccess_1, `localWrite_1] do
        unless ((← getLCtx).findFromUserName? name).isSome do
          throwError "a store's own hypothesis {name} is missing"
      -- The evidence a store unpacks into its named hypotheses is cleared with it.
      for declaration in ← getLCtx do
        let base := declaration.userName.eraseMacroScopes
        if [`snapshotLocated, `snapshotStored, `snapshotRest].contains base then
          throwError "a store's unpacked evidence {declaration.userName} is still in scope"
  -- The entry memory's facts are still there for a proof that states them.
  have _ : ValidCall memory inputs outputs := by assumption
  have _ : CompleteWritableHomes memory boundary twoStores.localKinds slots := by assumption
  have _ : CompleteWritableHomes storedLocal_1 boundary twoStores.localKinds slots := walkHomes
  have _ : MemoryBelow boundary memory memory := by assumption
  have _ : AccessBelow memory.nextIdentity memory memory := by assumption
  trivial

#print axioms entry_facts_stay

/-- A theorem may name its own memory `stored`: the walk clears restated facts only at the
    memories it introduced, so the caller's facts at that memory stay in scope after two stores,
    whatever their memory is called. -/
theorem caller_memory_named_stored (stored : Memory) (slots : List LocalSlot) (boundary : Nat)
    (homes : CompleteWritableHomes stored boundary twoStores.localKinds slots)
    (inputs outputs : List ArgumentView) (valid : ValidCall stored inputs outputs)
    (first second : BitVec 64) :
    WP (Execution (fun fuel => run [twoStores] fuel 0 0
      [.scalar (.i64 first), .scalar (.i64 second)] ⟨0, slots, [], 0, []⟩ [] stored))
      (fun _ => True) := by
  have formed := valid.wellFormed
  have preserved := MemoryBelow.refl boundary stored
  have authority := (MemoryBelow.refl stored.nextIdentity stored).accessBelow
  have snapshots := LocalSnapshots.empty stored slots
  cil_contract_steps (snapshots := snapshots) []
  have _ : ValidCall stored inputs outputs := by assumption
  have _ : CompleteWritableHomes stored boundary twoStores.localKinds slots := by assumption
  have _ : MemoryBelow boundary stored stored := by assumption
  trivial

#print axioms caller_memory_named_stored

-- `cil_cheap_assumption` closes what `assumption` closes when the hypothesis states the goal
-- through a head that unfolds at reducible transparency, in either direction.
example (left right : Nat) (greater : left > right) : right < left := by cil_cheap_assumption
example (left right : Nat) (less : right < left) : left > right := by cil_cheap_assumption
example (left right : Nat) (atLeast : left ≥ right) : right ≤ left := by cil_cheap_assumption
example (left right : Nat) (atMost : right ≤ left) : left ≥ right := by cil_cheap_assumption
example (left right : Nat) (apart : left ≠ right) : ¬ left = right := by cil_cheap_assumption
example (left right : Nat) (apart : ¬ left = right) : left ≠ right := by cil_cheap_assumption

/-- Anonymous elaborated snapshot expressions (`LocalSnapshots.empty _ _`) work directly in
    `cil_contract_steps (snapshots := ...)`. -/
theorem anonymous_snapshot_term (memory : Memory) (slots : List LocalSlot) (boundary : Nat)
    (homes : CompleteWritableHomes memory boundary [.word64] slots)
    (formed : memory.WellFormed) (word : BitVec 64) :
    WP (Execution (fun fuel => run [reloadWord] fuel 0 0
      [.scalar (.i64 word)] ⟨0, slots, [], 0, []⟩ [] memory))
      (fun result => result.2 = [.scalar (.i64 word)]) := by
  cil_contract_steps (snapshots := LocalSnapshots.empty _ _) []
  rfl

#print axioms anonymous_snapshot_term

/-- A method that stores a local, zeroes an output aggregate reference with `initobj`, and then
    reloads the saved local. -/
@[cil_code] def initobjOutputWithLocal : CIL.Method := {
  environment := Tests.WordFields.pairEnvironment
  code := [.ldarg 0, .stloc 0, .ldarg 1, .initobj (.aggregate "T::Pair" 0), .ldloc 0, .ret]
  locals := [.i64 0], localKinds := [.word64], returnsValue := true }

/-- `initobj` on a valid output argument reference steps cleanly in snapshot mode and preserves
    earlier local snapshots across the zeroing write. -/
theorem initobj_output_in_snapshot_mode (memory : Memory) (slots : List LocalSlot)
    (homes : CompleteWritableHomes memory memory.nextIdentity [.word64] slots)
    (output : Reference) (valid : ValidCall memory [] [pair output]) (word : CIL.W64) :
    WP (Execution (fun fuel => run [initobjOutputWithLocal] fuel 0 0
      [.scalar (.i64 word), .reference (.address output)] ⟨0, slots, [], 0, []⟩ [] memory))
      (fun result => result.2 = [.scalar (.i64 word)]) := by
  have formed := valid.wellFormed
  cil_contract_steps (snapshots := LocalSnapshots.empty _ _) []
  rfl

#print axioms initobj_output_in_snapshot_mode

/-- `Vector128<ulong>` type expression for `stobj` snapshot tests. -/
@[cil_code] def vector128UInt64 : CIL.Extraction.TypeExpr :=
  .apply (.constructor CIL.Extraction.intrinsicsScope "System.Runtime.Intrinsics.Vector128`1")
    (.primitive .uint64)

/-- A method that stores a local, writes a 128-bit vector to an output view via `stobj`, and
    reloads the saved local. -/
@[cil_code] def stobjOutputWithLocal : CIL.Method := {
  environment := Tests.WordFields.pairEnvironment
  code := [.ldarg 0, .stloc 0, .ldarg 1, .ldarg 2, .stobj vector128UInt64, .ldloc 0, .ret]
  locals := [.i64 0], localKinds := [.word64], returnsValue := true }

/-- `stobj` of a 128-bit vector into a valid output view steps cleanly in snapshot mode and
    preserves earlier local snapshots. -/
theorem stobj_output_in_snapshot_mode (memory : Memory) (slots : List LocalSlot)
    (homes : CompleteWritableHomes memory memory.nextIdentity [.word64] slots)
    (output : Reference) (valid : ValidCall memory [] [pair output])
    (word : CIL.W64) (vec : BitVec 128) :
    WP (Execution (fun fuel => run [stobjOutputWithLocal] fuel 0 0
      [.scalar (.i64 word), .reference (.address output), .scalar (.v128 vec)]
      ⟨0, slots, [], 0, []⟩ [] memory))
      (fun result => result.2 = [.scalar (.i64 word)]) := by
  have formed := valid.wellFormed
  cil_contract_steps (snapshots := LocalSnapshots.empty _ _) []
  rfl

#print axioms stobj_output_in_snapshot_mode

/-- A synthetic `Unsafe.Add<ulong>` call reference. -/
private def unsafeAddUInt64Ref : CIL.Extraction.MethodRef :=
  let word := CIL.Extraction.TypeExpr.primitive .uint64
  { owner := CIL.Extraction.unsafeOwner, name := name!"Add", hasThis := false,
    genericArity := 1, methodArguments := [word],
    parameters := [.byref word, .primitive .int32], returnType := .byref word }

/-- A method that stores a local, displaces an output view with `Unsafe.Add<ulong>` by 1 element,
    stores a 64-bit word with `stind.i8`, and reloads the local. -/
@[cil_code] def unsafeAddOutputWithLocal : CIL.Method := {
  environment := Tests.WordFields.pairEnvironment
  code := [.ldarg 0, .stloc 0, .ldarg 1, .ldc_i4 1, .call unsafeAddUInt64Ref {},
    .ldarg 0, .stind .i8, .ldloc 0, .ret]
  locals := [.i64 0], localKinds := [.word64], returnsValue := true }

/-- `Unsafe.Add`-displaced `stind.i8` into a valid output view steps in snapshot mode without
    hand-supplied element-add or write facts. -/
theorem unsafe_add_output_store_in_snapshot_mode (memory : Memory) (slots : List LocalSlot)
    (homes : CompleteWritableHomes memory memory.nextIdentity [.word64] slots)
    (output : Reference) (valid : ValidCall memory [] [pair output]) (word : CIL.W64) :
    WP (Execution (fun fuel => run [unsafeAddOutputWithLocal] fuel 0 0
      [.scalar (.i64 word), .reference (.address output)] ⟨0, slots, [], 0, []⟩ [] memory))
      (fun result => result.2 = [.scalar (.i64 word)]) := by
  have formed := valid.wellFormed
  cil_contract_steps (snapshots := LocalSnapshots.empty _ _) []
  rfl

#print axioms unsafe_add_output_store_in_snapshot_mode

/-- A method that stores a local, writes both fields of a pair output via `ldflda` + `stind.i8`,
    and reloads the local. -/
@[cil_code] def repeatedLdfldaOutput : CIL.Method := {
  environment := Tests.WordFields.pairEnvironment
  code := [.ldarg 0, .stloc 0,
    .ldarg 1, .ldflda Tests.WordFields.low, .ldarg 0, .stind .i8,
    .ldarg 1, .ldflda Tests.WordFields.high, .ldarg 2, .stind .i8,
    .ldloc 0, .ret]
  locals := [.i64 0], localKinds := [.word64], returnsValue := true }

/-- Repeated `ldflda` + `stind.i8` stores into fields of an output view step in snapshot mode
    without hand-supplied address or write facts after the first store. -/
theorem repeated_ldflda_stind_in_snapshot_mode (memory : Memory) (slots : List LocalSlot)
    (homes : CompleteWritableHomes memory memory.nextIdentity [.word64] slots)
    (output : Reference) (valid : ValidCall memory [] [pair output]) (lo hi : CIL.W64) :
    WP (Execution (fun fuel => run [repeatedLdfldaOutput] fuel 0 0
      [.scalar (.i64 lo), .reference (.address output), .scalar (.i64 hi)]
      ⟨0, slots, [], 0, []⟩ [] memory))
      (fun result => result.2 = [.scalar (.i64 lo)]) := by
  have formed := valid.wellFormed
  cil_contract_steps (snapshots := LocalSnapshots.empty _ _) []
  rfl

#print axioms repeated_ldflda_stind_in_snapshot_mode

/-- Local stores carry `StaticWorldValid`, emit `localGrown`, and archive earlier `MemoryBelow`
    hypotheses under fresh names while keeping the latest chain under its original name. -/
theorem snapshot_static_world_grown_and_below_history (memory : Memory) (slots : List LocalSlot)
    (boundary : Nat) (descriptors : List CIL.StaticDescriptor)
    (homes : CompleteWritableHomes memory boundary twoStores.localKinds slots)
    (formed : memory.WellFormed) (world : StaticWorldValid descriptors memory)
    (first second : BitVec 64) :
    WP (Execution (fun fuel => run [twoStores] fuel 0 0
      [.scalar (.i64 first), .scalar (.i64 second)] ⟨0, slots, [], 0, []⟩ [] memory))
      (fun result => StaticWorldValid descriptors result.1 ∧
        MemoryBelow boundary memory result.1 ∧
        memory.nextIdentity ≤ result.1.nextIdentity) := by
  have preserved := MemoryBelow.refl boundary memory
  cil_contract_steps (snapshots := LocalSnapshots.empty _ _) []
  have _ : MemoryBelow boundary memory memory := preserved_1
  exact ⟨world, preserved, Nat.le_trans localGrown localGrown_1⟩

#print axioms snapshot_static_world_grown_and_below_history

/-- A method whose locals interleave two `word64` homes around a `reference` slot. -/
@[cil_code] def interleavedHomesMethod : CIL.Method := {
  code := [.ldarg 0, .stloc 0, .ldarg 1, .stloc 2, .ldloc 0, .pop, .ldloc 2, .ret]
  locals := [.i64 0, .i64 0, .i64 0]
  localKinds := [.word64, .reference, .word64], returnsValue := true }

/-- Interleaved `WritableHomes` with a non-home slot between byte homes step stores and reloads
    in snapshot mode. -/
theorem interleaved_writable_homes_snapshot (memory : Memory) (home0 home2 : Reference)
    (boundary : Nat)
    (homes : WritableHomes memory boundary interleavedHomesMethod.localKinds
      [.bytes .word64 home0, .root none, .bytes .word64 home2])
    (formed : memory.WellFormed) (first second : BitVec 64) :
    WP (Execution (fun fuel => run [interleavedHomesMethod] fuel 0 0
      [.scalar (.i64 first), .scalar (.i64 second)]
      ⟨0, [.bytes .word64 home0, .root none, .bytes .word64 home2], [], 0, []⟩
      [] memory))
      (fun result => result.2 = [.scalar (.i64 second)]) := by
  cil_contract_steps (snapshots := LocalSnapshots.empty _ _) []
  rfl

#print axioms interleaved_writable_homes_snapshot

/-- A method that stores a local and returns its address via `ldloca`. -/
@[cil_code] def storeAndTakeAddress : CIL.Method := {
  code := [.ldarg 0, .stloc 0, .ldloca 0, .ret]
  locals := [.i64 0], localKinds := [.word64], returnsValue := true }

/-- `ldloca` on a byte-backed local steps in snapshot mode using the home facts in scope. -/
theorem ldloca_in_snapshot_mode (memory : Memory) (home : Reference) (boundary : Nat)
    (homes : CompleteWritableHomes memory boundary [.word64] [.bytes .word64 home])
    (formed : memory.WellFormed) (word : BitVec 64) :
    WP (Execution (fun fuel => run [storeAndTakeAddress] fuel 0 0
      [.scalar (.i64 word)] ⟨0, [.bytes .word64 home], [], 0, []⟩ [] memory))
      (fun result => result.2 = [.reference (.address home)]) := by
  cil_contract_steps (snapshots := LocalSnapshots.empty _ _) []
  rfl

#print axioms ldloca_in_snapshot_mode

/-- Helper method reference for snapshot call propagation tests. -/
private def snapshotHelperRef : CIL.Extraction.MethodRef :=
  let word := CIL.Extraction.TypeExpr.primitive .uint64
  { owner := .atom "T" "Helpers" .classType, name := name!"Helper", hasThis := false,
    genericArity := 0, parameters := [word], returnType := word }

/-- A method that stores a local, calls a memory-preserving helper, and reloads the local. -/
@[cil_code] def callEqualPostCaller : CIL.Method := {
  code := [.ldarg 0, .stloc 0, .ldarg 0, .call snapshotHelperRef {}, .pop, .ldloc 0, .ret]
  locals := [.i64 0], localKinds := [.word64], returnsValue := true
  links := [(3, .direct 1)] }

/-- A trivial helper that returns its argument without modifying memory. -/
@[cil_code] def equalPostHelper : CIL.Method := {
  code := [.ldarg 0, .ret], locals := [], returnsValue := true }

/-- A helper contract whose postcondition equates `after = before`. -/
def equalPostContract : MethodContract (BitVec 64) (BitVec 64) where
  args w := [.scalar (.i64 w)]
  results w := [.scalar (.i64 w)]
  pre _ _ := True
  footprint _ := []
  post w before after result := after = before.enterActivation ∧ result = w

theorem equalPostContract_holds :
    equalPostContract.Holds [callEqualPostCaller, equalPostHelper] 1 := by
  intro w memory _
  refine ⟨3, (memory.enterActivation, [.scalar (.i64 w)]), ?_, Confined.enterActivation [] memory,
    w, rfl, rfl, rfl⟩
  cil_checked_steps []

#print axioms equalPostContract_holds

/-- A callee with an equality postcondition (`after = before`) keeps `LocalSnapshots` and
    `StaticWorldValid` alive across the call in snapshot mode. -/
theorem equality_post_call_in_snapshot_mode (memory : Memory) (slots : List LocalSlot)
    (boundary : Nat) (descriptors : List CIL.StaticDescriptor)
    (homes : CompleteWritableHomes memory boundary [.word64] slots)
    (formed : memory.WellFormed) (world : StaticWorldValid descriptors memory)
    (word : BitVec 64) :
    WP (Execution (fun fuel => run [callEqualPostCaller, equalPostHelper] fuel 0 0
      [.scalar (.i64 word)] ⟨0, slots, [], 0, []⟩ [] memory))
      (fun result => result.2 = [.scalar (.i64 word)] ∧
        StaticWorldValid descriptors result.1) := by
  cil_contract_steps (snapshots := LocalSnapshots.empty _ _) [equalPostContract_holds]
  refine ⟨rfl, ?_⟩
  rw [lastCall.post.1]
  exact storedLocal.enterActivation_setup.staticWorld _ (by cil_well_formed_side) world

#print axioms equality_post_call_in_snapshot_mode

/-- Helper method reference taking a `byref uint64` and a `uint64`. -/
private def writeHomeHelperRef : CIL.Extraction.MethodRef :=
  let word := CIL.Extraction.TypeExpr.primitive .uint64
  { owner := .atom "T" "Helpers" .classType, name := name!"WriteHome", hasThis := false,
    genericArity := 0, parameters := [.byref word, word], returnType := .void }

/-- A method that stores two locals, calls a helper that writes local 0 by address, and reloads
    both local 1 (preserved) and local 0 (updated). -/
@[cil_code] def callPrivateHomeCaller : CIL.Method := {
  code := [.ldarg 0, .stloc 0, .ldarg 1, .stloc 1,
    .ldloca 0, .ldarg 2, .call writeHomeHelperRef {},
    .ldloc 1, .pop, .ldloc 0, .ret]
  locals := [.i64 0, .i64 0], localKinds := [.word64, .word64], returnsValue := true
  links := [(6, .direct 1)] }

/-- A helper that writes its second argument into the `uint64` reference passed as arg 0. -/
@[cil_code] def writeHomeHelper : CIL.Method := {
  code := [.ldarg 0, .ldarg 1, .stind .i8, .ret], locals := [], returnsValue := false }

/-- Contract for a helper writing a single 8-byte reference and reading back `numberBytes`. -/
def writeHomeContract : MethodContract (Reference × BitVec 64) Unit where
  args input := [.reference (.address input.1), .scalar (.i64 input.2)]
  results _ := []
  pre input memory := memory.WellFormed ∧ access memory input.1 8 1 true = .ok ()
  footprint input := [(input.1, 8)]
  post input _ after _ := read after input.1 8 1 = .ok (numberBytes input.2.toNat 8)

theorem writeHomeContract_holds :
    writeHomeContract.Holds [callPrivateHomeCaller, writeHomeHelper] 1 := by
  intro input memory pre
  rcases input with ⟨target, w⟩
  rcases pre with ⟨formed, ready⟩
  have readyBytes : access memory.enterActivation target (numberBytes w.toNat 8).length 1 true =
      .ok () := by
    simpa [numberBytes_length] using ready
  obtain ⟨after, written⟩ := write_succeeds readyBytes
  have loaded : read after target 8 1 = .ok (numberBytes w.toNat 8) := by
    simpa [numberBytes_length] using write_readback _ _ _ _ _ written
  have confined : Confined [(target, 8)] memory after := by
    have c := Confined.write (footprint := [(target, (numberBytes w.toNat 8).length)]) written
      (by simp)
    apply (Confined.enterActivation _ memory).trans
    simpa [numberBytes_length] using c
  have refFormed := access_reference_valid _ _ _ _ _ ready
  refine ⟨5, (after, []), ?_, confined, (), rfl, loaded⟩
  cil_checked_steps [refFormed, written]

#print axioms writeHomeContract_holds

/-- A helper call writing a single private local home updates that home's snapshot via
    `LocalSnapshots.after_helper_write` and preserves other homes' snapshots. -/
theorem private_home_helper_call_in_snapshot_mode (memory : Memory) (home0 home1 : Reference)
    (boundary : Nat)
    (homes : CompleteWritableHomes memory boundary [.word64, .word64]
      [.bytes .word64 home0, .bytes .word64 home1])
    (formed : memory.WellFormed) (first second updated : BitVec 64) :
    WP (Execution (fun fuel => run [callPrivateHomeCaller, writeHomeHelper] fuel 0 0
      [.scalar (.i64 first), .scalar (.i64 second), .scalar (.i64 updated)]
      ⟨0, [.bytes .word64 home0, .bytes .word64 home1], [], 0, []⟩ [] memory))
      (fun result => result.2 = [.scalar (.i64 updated)]) := by
  cil_contract_steps (snapshots := LocalSnapshots.empty _ _) [writeHomeContract_holds]
  rfl

#print axioms private_home_helper_call_in_snapshot_mode

/-- A vector staged in a private local survives a helper writing the adjacent word. -/
@[cil_code] def stagedVector : CIL.Method := {
  code := [.ldarg 0, .stloc 0, .ldarg 1, .stloc 1,
    .ldloca 1, .ldarg 2, .call writeHomeHelperRef {},
    .ldloc 0, .stloc 0, .ldloc 1, .pop, .ldloc 0, .ret]
  locals := [.v128 0, .i64 0], localKinds := [.vector128, .word64], returnsValue := true
  links := [(6, .direct 1)] }

bind_entry stagedEntry (caller : Memory) (vector : BitVec 128) (first updated : BitVec 64)
    (formed : caller.WellFormed) := stagedVector
  with [.scalar (.v128 vector), .scalar (.i64 first), .scalar (.i64 updated)]
  from caller allocating formed

/-- The snapshot walk includes allocating frame entry and a store after the call. -/
theorem staged_vector_invoke (caller : Memory) (vector : BitVec 128) (first updated : BitVec 64)
    (formed : caller.WellFormed)
    (helper : writeHomeContract.Holds [stagedVector, writeHomeHelper] 1) :
    WP (Execution (fun fuel => invoke [stagedVector, writeHomeHelper] fuel 0
      [.scalar (.v128 vector), .scalar (.i64 first), .scalar (.i64 updated)] caller))
      (fun result => result.2 = [.scalar (.v128 vector)]) := by
  obtain ⟨_, _, _, enter⟩ := stagedEntry.checked caller vector first updated formed
  have frame := enter.frame []
  cil_contract_steps (snapshots := frame.snapshots) [enter.setup, helper]
  rfl
#print axioms staged_vector_invoke

/-- The same instructions starting at an already allocated frame, for proof cost comparison. -/
theorem staged_vector_run (entered : Memory) (vector : BitVec 128) (first updated : BitVec 64)
    (vectorHome wordHome : Reference) (boundary : Nat)
    (homes : CompleteWritableHomes entered boundary stagedVector.localKinds
      [.bytes .vector128 vectorHome, .bytes .word64 wordHome])
    (formed : entered.WellFormed)
    (helper : writeHomeContract.Holds [stagedVector, writeHomeHelper] 1) :
    WP (Execution (fun fuel => run [stagedVector, writeHomeHelper] fuel 0 0
      [.scalar (.v128 vector), .scalar (.i64 first), .scalar (.i64 updated)]
      ⟨0, [.bytes .vector128 vectorHome, .bytes .word64 wordHome], [], 0, []⟩ [] entered))
      (fun result => result.2 = [.scalar (.v128 vector)]) := by
  cil_contract_steps (snapshots := LocalSnapshots.empty _ _) [helper]
  rfl
#print axioms staged_vector_run

/-- Alternating stores and helper calls to the byte home after a reference slot. -/
@[cil_code] def repeatedHomeCalls : CIL.Method := {
  code := [
    .ldarg 0, .stloc 1, .ldloca 1, .ldarg 1, .call writeHomeHelperRef {},
    .ldarg 0, .stloc 1, .ldloca 1, .ldarg 1, .call writeHomeHelperRef {},
    .ldarg 0, .stloc 1, .ldloca 1, .ldarg 1, .call writeHomeHelperRef {},
    .ldarg 0, .stloc 1, .ldloca 1, .ldarg 1, .call writeHomeHelperRef {},
    .ldarg 0, .stloc 1, .ldloca 1, .ldarg 1, .call writeHomeHelperRef {},
    .ldarg 0, .stloc 1, .ldloca 1, .ldarg 1, .call writeHomeHelperRef {},
    .ldloc 1, .ret]
  locals := [.i64 0, .i64 0], localKinds := [.reference, .word64], returnsValue := true
  links := [(4, .direct 1), (9, .direct 1), (14, .direct 1), (19, .direct 1),
    (24, .direct 1), (29, .direct 1)] }

/-- Each call retains caller memory below the entry watermark, even without a growth chain
    from the caller to the entered memory. The last helper's write determines the result. -/
theorem repeated_home_calls_keep_caller (caller entered : Memory) (home : Reference)
    (homes : WritableHomes entered caller.nextIdentity repeatedHomeCalls.localKinds
      [.root none, .bytes .word64 home])
    (formed : entered.WellFormed) (kept : MemoryBelow caller.nextIdentity caller entered)
    (helper : writeHomeContract.Holds [repeatedHomeCalls, writeHomeHelper] 1)
    (first updated : BitVec 64) :
    WP (Execution (fun fuel => run [repeatedHomeCalls, writeHomeHelper] fuel 0 0
      [.scalar (.i64 first), .scalar (.i64 updated)]
      ⟨0, [.root none, .bytes .word64 home], [], 0, []⟩ [] entered))
      (fun result => result.2 = [.scalar (.i64 updated)] ∧
        MemoryBelow caller.nextIdentity caller result.1) := by
  cil_contract_steps (snapshots := LocalSnapshots.empty _ _) [helper]
  exact ⟨rfl, kept⟩

#print axioms repeated_home_calls_keep_caller

/-- Twice the store and helper pairs of `repeatedHomeCalls`, with the same final load. -/
@[cil_code] def twelveHomeCalls : CIL.Method := {
  code := [
    .ldarg 0, .stloc 1, .ldloca 1, .ldarg 1, .call writeHomeHelperRef {},
    .ldarg 0, .stloc 1, .ldloca 1, .ldarg 1, .call writeHomeHelperRef {},
    .ldarg 0, .stloc 1, .ldloca 1, .ldarg 1, .call writeHomeHelperRef {},
    .ldarg 0, .stloc 1, .ldloca 1, .ldarg 1, .call writeHomeHelperRef {},
    .ldarg 0, .stloc 1, .ldloca 1, .ldarg 1, .call writeHomeHelperRef {},
    .ldarg 0, .stloc 1, .ldloca 1, .ldarg 1, .call writeHomeHelperRef {},
    .ldarg 0, .stloc 1, .ldloca 1, .ldarg 1, .call writeHomeHelperRef {},
    .ldarg 0, .stloc 1, .ldloca 1, .ldarg 1, .call writeHomeHelperRef {},
    .ldarg 0, .stloc 1, .ldloca 1, .ldarg 1, .call writeHomeHelperRef {},
    .ldarg 0, .stloc 1, .ldloca 1, .ldarg 1, .call writeHomeHelperRef {},
    .ldarg 0, .stloc 1, .ldloca 1, .ldarg 1, .call writeHomeHelperRef {},
    .ldarg 0, .stloc 1, .ldloca 1, .ldarg 1, .call writeHomeHelperRef {},
    .ldloc 1, .ret]
  locals := [.i64 0, .i64 0], localKinds := [.reference, .word64], returnsValue := true
  links := [(4, .direct 1), (9, .direct 1), (14, .direct 1), (19, .direct 1),
    (24, .direct 1), (29, .direct 1), (34, .direct 1), (39, .direct 1),
    (44, .direct 1), (49, .direct 1), (54, .direct 1), (59, .direct 1)] }

open Lean Elab Tactic Meta in
/-- Only the last call's private snapshots survive. The first store's named evidence,
    the caller chain and the value written by the final helper remain available. -/
theorem twelve_home_calls_keep_caller (caller entered : Memory) (home : Reference)
    (homes : WritableHomes entered caller.nextIdentity twelveHomeCalls.localKinds
      [.root none, .bytes .word64 home])
    (formed : entered.WellFormed) (kept : MemoryBelow caller.nextIdentity caller entered)
    (helper : writeHomeContract.Holds [twelveHomeCalls, writeHomeHelper] 1)
    (first updated : BitVec 64) :
    WP (Execution (fun fuel => run [twelveHomeCalls, writeHomeHelper] fuel 0 0
      [.scalar (.i64 first), .scalar (.i64 updated)]
      ⟨0, [.root none, .bytes .word64 home], [], 0, []⟩ [] entered))
      (fun result => result.2 = [.scalar (.i64 updated)] ∧
        MemoryBelow caller.nextIdentity caller result.1) := by
  cil_contract_steps (snapshots := LocalSnapshots.empty _ _) [helper]
  run_tac withMainContext do
    let context ← getLCtx
    let mut carried : Nat := 0
    for decl in context do
      if decl.userName.hasMacroScopes && decl.userName.eraseMacroScopes == `localSnapshots &&
          decl.type.isAppOfArity ``LocalSnapshots 3 then
        carried := carried + 1
    unless carried == 1 do throwError "expected one private snapshot, found {carried}"
    for name in [`localSnapshots, `localBelow, `localSnapshots_11, `localBelow_11] do
      unless (context.findFromUserName? name).isSome do
        throwError "missing store evidence {name}"
  exact ⟨rfl, kept⟩

#print axioms twelve_home_calls_keep_caller

/-- A method that stores a local, calls a helper writing an external output reference, and
    reloads the local. -/
@[cil_code] def callApartOutputCaller : CIL.Method := {
  code := [.ldarg 0, .stloc 0, .ldarg 1, .ldarg 0, .call writeHomeHelperRef {}, .ldloc 0, .ret]
  locals := [.i64 0], localKinds := [.word64], returnsValue := true
  links := [(4, .direct 1)] }

theorem writeHomeContract_holds_apart :
    writeHomeContract.Holds [callApartOutputCaller, writeHomeHelper] 1 := by
  intro input memory pre
  rcases input with ⟨target, w⟩
  rcases pre with ⟨formed, ready⟩
  have readyBytes : access memory.enterActivation target (numberBytes w.toNat 8).length 1 true =
      .ok () := by
    simpa [numberBytes_length] using ready
  obtain ⟨after, written⟩ := write_succeeds readyBytes
  have loaded : read after target 8 1 = .ok (numberBytes w.toNat 8) := by
    simpa [numberBytes_length] using write_readback _ _ _ _ _ written
  have confined : Confined [(target, 8)] memory after := by
    have c := Confined.write (footprint := [(target, (numberBytes w.toNat 8).length)]) written
      (by simp)
    apply (Confined.enterActivation _ memory).trans
    simpa [numberBytes_length] using c
  have refFormed := access_reference_valid _ _ _ _ _ ready
  refine ⟨5, (after, []), ?_, confined, (), rfl, loaded⟩
  cil_checked_steps [refFormed, written]

#print axioms writeHomeContract_holds_apart

/-- A helper call whose footprint allocations all lie below the local homes' boundary preserves
    all local snapshots via `LocalSnapshots.after_confined_below`. -/
theorem apart_footprint_call_in_snapshot_mode (memory : Memory) (slots : List LocalSlot)
    (homes : CompleteWritableHomes memory memory.nextIdentity [.word64] slots)
    (output : Reference) (valid : ValidCall memory [] [pair output]) (word : CIL.W64) :
    WP (Execution (fun fuel => run [callApartOutputCaller, writeHomeHelper] fuel 0 0
      [.scalar (.i64 word), .reference (.address output)]
      ⟨0, slots, [], 0, []⟩ [] memory))
      (fun result => result.2 = [.scalar (.i64 word)]) := by
  have formed := valid.wellFormed
  cil_contract_steps (snapshots := LocalSnapshots.empty _ _) [writeHomeContract_holds_apart]
  rfl

#print axioms apart_footprint_call_in_snapshot_mode

/-- Helper method reference taking a `uint64` and two `byref uint64` homes. -/
private def addWithCarryRef : CIL.Extraction.MethodRef :=
  let word := CIL.Extraction.TypeExpr.primitive .uint64
  { owner := .atom "T" "Helpers" .classType, name := name!"AddWithCarry", hasThis := false,
    genericArity := 0, parameters := [word, .byref word, .byref word], returnType := .void }

/-- Caller storing homes 0 and 2, passing never-stored `out` homes 1 and 3 to two chained
    two-home helper calls, and reloading all four homes. -/
@[cil_code] def chainedTwoHomeCaller : CIL.Method := {
  code := [
    .ldarg 0, .stloc 0, .ldarg 1, .stloc 2,
    .ldarg 2, .ldloca 0, .ldloca 1, .call addWithCarryRef {},
    .ldarg 3, .ldloca 0, .ldloca 3, .call addWithCarryRef {},
    .ldloc 2, .pop, .ldloc 1, .pop, .ldloc 0, .pop, .ldloc 3, .ret]
  locals := [.i64 0, .i64 0, .i64 0, .i64 0]
  localKinds := [.word64, .word64, .word64, .word64]
  returnsValue := true
  links := [(7, .direct 1), (11, .direct 1)] }

/-- Stub body for abstract multi-home helper contract tests. -/
@[cil_code] def stubHelper : CIL.Method := {
  code := [.ret], locals := [], returnsValue := false }

/-- Contract for a two-home carry helper writing both `byref uint64` targets. -/
def addWithCarryContract : MethodContract (BitVec 64 × Reference × Reference) Unit where
  args input :=
    [.scalar (.i64 input.1), .reference (.address input.2.1), .reference (.address input.2.2)]
  results _ := []
  pre input memory := memory.WellFormed ∧
    access memory input.2.1 8 1 true = .ok () ∧
    access memory input.2.2 8 1 true = .ok ()
  footprint input := [(input.2.1, 8), (input.2.2, 8)]
  post input _ after _ :=
    read after input.2.1 8 1 = .ok (numberBytes (input.1 + 1).toNat 8) ∧
    read after input.2.2 8 1 = .ok (numberBytes (input.1 + 2).toNat 8)

/-- Chained two-home helper calls update both written homes, preserve untouched homes, emit
    `form` and `access` for never-stored `out` homes, and carry `ValidCall` and caller reads. -/
theorem chained_two_home_calls_in_snapshot_mode (memory : Memory)
    (h0 h1 h2 h3 inRef outRef : Reference)
    (homes : CompleteWritableHomes memory memory.nextIdentity
      [.word64, .word64, .word64, .word64]
      [.bytes .word64 h0, .bytes .word64 h1, .bytes .word64 h2, .bytes .word64 h3])
    (valid : ValidCall memory [pair inRef] [pair outRef])
    (callerRead : read memory inRef 8 1 = .ok (numberBytes 42 8))
    (hHelper : addWithCarryContract.Holds [chainedTwoHomeCaller, stubHelper] 1)
    (c0 keep x0 x1 : BitVec 64) :
    WP (Execution (fun fuel => run [chainedTwoHomeCaller, stubHelper] fuel 0 0
      [.scalar (.i64 c0), .scalar (.i64 keep), .scalar (.i64 x0), .scalar (.i64 x1)]
      ⟨0, [.bytes .word64 h0, .bytes .word64 h1, .bytes .word64 h2, .bytes .word64 h3],
        [], 0, []⟩ [] memory))
      (fun result => result.2 = [.scalar (.i64 (x1 + 2))] ∧
        ValidCall result.1 [pair inRef] [pair outRef] ∧
        read result.1 inRef 8 1 = .ok (numberBytes 42 8)) := by
  have formed := valid.wellFormed
  have inBound : inRef.allocation < memory.nextIdentity :=
    valid.input_bound (input := pair inRef) (by simp)
  cil_contract_steps (snapshots := LocalSnapshots.empty _ _) [hHelper]
  exact ⟨rfl, by assumption, callerRead⟩

#print axioms chained_two_home_calls_in_snapshot_mode

/-- A caller passing its word home to a helper twice, with the home's own value as the input of
    each call, then returning the home. -/
@[cil_code] def remainderTwiceCaller : CIL.Method := {
  code := [.ldarg 0, .stloc 0,
    .ldloca 0, .ldloc 0, .call writeHomeHelperRef {},
    .ldloca 0, .ldloc 0, .call writeHomeHelperRef {},
    .ldloc 0, .ret]
  locals := [.i64 0], localKinds := [.word64], returnsValue := true
  links := [(4, .direct 1), (7, .direct 1)] }

/-- Contract for a helper whose readback is a natural number, not the `toNat` of a word. -/
def remainderHomeContract : MethodContract (Reference × BitVec 64) Unit where
  args input := [.reference (.address input.1), .scalar (.i64 input.2)]
  results _ := []
  pre input memory := memory.WellFormed ∧ access memory input.1 8 1 true = .ok ()
  footprint input := [(input.1, 8)]
  post input _ after _ := read after input.1 8 1 = .ok (numberBytes (input.2.toNat % 10) 8)

/-- A helper readback stated over a natural number is remembered as that number's word, so the
    home reads back after the call, feeds the next call, and is returned. -/
theorem number_readback_calls_in_snapshot_mode (memory : Memory) (home : Reference)
    (boundary : Nat)
    (homes : CompleteWritableHomes memory boundary [.word64] [.bytes .word64 home])
    (formed : memory.WellFormed)
    (hHelper : remainderHomeContract.Holds [remainderTwiceCaller, stubHelper] 1)
    (first : BitVec 64) :
    WP (Execution (fun fuel => run [remainderTwiceCaller, stubHelper] fuel 0 0
      [.scalar (.i64 first)] ⟨0, [.bytes .word64 home], [], 0, []⟩ [] memory))
      (fun result => result.2 =
        [.scalar (.i64 (BitVec.ofNat 64 ((BitVec.ofNat 64 (first.toNat % 10)).toNat % 10)))]) := by
  cil_contract_steps (snapshots := LocalSnapshots.empty _ _) [hHelper]
  rfl

#print axioms number_readback_calls_in_snapshot_mode

/-- Helper method reference writing four `byref` vector homes. -/
private def prepareAddRef : CIL.Extraction.MethodRef :=
  let word := CIL.Extraction.TypeExpr.primitive .uint64
  { owner := .atom "T" "Helpers" .classType, name := name!"PrepareAdd", hasThis := false,
    genericArity := 0, parameters := [.byref word, .byref word, .byref word, .byref word],
    returnType := .void }

/-- Caller passing four never-stored `.vector256` homes to one helper and reloading all four. -/
@[cil_code] def prepareFourVectorsCaller : CIL.Method := {
  code := [
    .ldloca 0, .ldloca 1, .ldloca 2, .ldloca 3, .call prepareAddRef {},
    .ldloc 0, .pop, .ldloc 1, .pop, .ldloc 2, .pop, .ldloc 3, .ret]
  locals := [.v256 0, .v256 0, .v256 0, .v256 0]
  localKinds := [.vector256, .vector256, .vector256, .vector256]
  returnsValue := true
  links := [(4, .direct 1)] }

/-- Contract for a four-home `.vector256` preparation helper. -/
def prepareAddContract (v0 v1 v2 v3 : BitVec 256) :
    MethodContract (Reference × Reference × Reference × Reference) Unit where
  args input := [.reference (.address input.1), .reference (.address input.2.1),
    .reference (.address input.2.2.1), .reference (.address input.2.2.2)]
  results _ := []
  pre input memory := memory.WellFormed ∧
    access memory input.1 32 1 true = .ok () ∧
    access memory input.2.1 32 1 true = .ok () ∧
    access memory input.2.2.1 32 1 true = .ok () ∧
    access memory input.2.2.2 32 1 true = .ok ()
  footprint input := [(input.1, 32), (input.2.1, 32), (input.2.2.1, 32), (input.2.2.2, 32)]
  post input _ after _ :=
    read after input.1 32 1 = .ok (numberBytes v0.toNat 32) ∧
    read after input.2.1 32 1 = .ok (numberBytes v1.toNat 32) ∧
    read after input.2.2.1 32 1 = .ok (numberBytes v2.toNat 32) ∧
    read after input.2.2.2 32 1 = .ok (numberBytes v3.toNat 32)

/-- Four never-stored `.vector256` `out` homes compose in one call and preserve `ValidCall`. -/
theorem four_vector_homes_call_in_snapshot_mode (memory : Memory) (h0 h1 h2 h3 outRef : Reference)
    (v0 v1 v2 v3 : BitVec 256)
    (homes : CompleteWritableHomes memory memory.nextIdentity
      [.vector256, .vector256, .vector256, .vector256]
      [.bytes .vector256 h0, .bytes .vector256 h1, .bytes .vector256 h2, .bytes .vector256 h3])
    (valid : ValidCall memory [] [pair outRef])
    (hHelper : (prepareAddContract v0 v1 v2 v3).Holds [prepareFourVectorsCaller, stubHelper] 1) :
    WP (Execution (fun fuel => run [prepareFourVectorsCaller, stubHelper] fuel 0 0
      []
      ⟨0, [.bytes .vector256 h0, .bytes .vector256 h1, .bytes .vector256 h2,
        .bytes .vector256 h3], [], 0, []⟩ [] memory))
      (fun result => result.2 = [.scalar (.v256 v3)] ∧ ValidCall result.1 [] [pair outRef]) := by
  have formed := valid.wellFormed
  cil_contract_steps (snapshots := LocalSnapshots.empty _ _) [hHelper]
  exact ⟨rfl, by assumption⟩

#print axioms four_vector_homes_call_in_snapshot_mode

/-- Helper method reference taking two words and a `ref uint64` carry counter. -/
private def addCountCarryRef : CIL.Extraction.MethodRef :=
  let word := CIL.Extraction.TypeExpr.primitive .uint64
  { owner := .atom "T" "Helpers" .classType, name := name!"AddAndCountCarry", hasThis := false,
    genericArity := 0, parameters := [word, word, .byref word], returnType := word }

/-- Caller passing a remembered local home to a helper whose contract takes a ghost input read
    from that home, followed by a caller argument load (`ldarg`/`ldind`) after the calls. -/
@[cil_code] def ghostCarryAndCallerRead : CIL.Method := {
  code := [
    .ldarg 0, .stloc 0,
    .ldarg 1, .ldarg 2, .ldloca 0, .call addCountCarryRef {}, .pop,
    .ldarg 1, .ldarg 2, .ldloca 0, .call addCountCarryRef {}, .pop,
    .ldarg 3, .ldind .i8, .pop,
    .ldloc 0, .ret]
  locals := [.i64 0], localKinds := [.word64], returnsValue := true
  links := [(5, .direct 1), (10, .direct 1)] }

/-- Contract whose fourth input field is a ghost word read from the `ref` home in `pre`. -/
def addCountCarryContract :
    MethodContract (BitVec 64 × BitVec 64 × Reference × BitVec 64) (BitVec 64) where
  args input :=
    [.scalar (.i64 input.1), .scalar (.i64 input.2.1), .reference (.address input.2.2.1)]
  results out := [.scalar (.i64 out)]
  pre input memory := memory.WellFormed ∧
    access memory input.2.2.1 8 1 true = .ok () ∧
    read memory input.2.2.1 8 1 = .ok (numberBytes input.2.2.2.toNat 8)
  footprint input := [(input.2.2.1, 8)]
  post input _ after out :=
    out = input.1 + input.2.1 ∧
    read after input.2.2.1 8 1 = .ok (numberBytes (input.2.2.2 + 1).toNat 8)

/-- Snapshot stepping offers remembered local home reads to callee preconditions (instantiating
    ghost contract inputs) and carries `ValidCall` and caller reads across private-home calls. -/
theorem ghost_snapshot_precondition_and_caller_read (memory : Memory)
    (h0 inRef outRef : Reference)
    (homes : CompleteWritableHomes memory memory.nextIdentity [.word64] [.bytes .word64 h0])
    (valid : ValidCall memory [pair inRef] [pair outRef])
    (inVal : BitVec 64) (inRead : read memory inRef 8 1 = .ok (numberBytes inVal.toNat 8))
    (hHelper : addCountCarryContract.Holds [ghostCarryAndCallerRead, stubHelper] 1)
    (c0 x y : BitVec 64) :
    WP (Execution (fun fuel => run [ghostCarryAndCallerRead, stubHelper] fuel 0 0
      [.scalar (.i64 c0), .scalar (.i64 x), .scalar (.i64 y), .reference (.address inRef)]
      ⟨0, [.bytes .word64 h0], [], 0, []⟩ [] memory))
      (fun result => result.2 = [.scalar (.i64 (c0 + 1 + 1))] ∧
        ValidCall result.1 [pair inRef] [pair outRef]) := by
  have formed := valid.wellFormed
  have inBound : inRef.allocation < memory.nextIdentity :=
    valid.input_bound (input := pair inRef) (by simp)
  have inFormed : form memory inRef = .ok inRef := read_reference_valid _ _ _ _ _ inRead
  cil_contract_steps (snapshots := LocalSnapshots.empty _ _) [hHelper, inRead, inFormed]
  exact ⟨rfl, by assumption⟩

#print axioms ghost_snapshot_precondition_and_caller_read

/-- Synthetic `Unsafe.Add<Vector128<ulong>>` call reference. -/
private def unsafeAddVec128Ref : CIL.Extraction.MethodRef :=
  { owner := CIL.Extraction.unsafeOwner, name := name!"Add", hasThis := false,
    genericArity := 1, methodArguments := [vector128UInt64],
    parameters := [.byref vector128UInt64, .primitive .int32],
    returnType := .byref vector128UInt64 }

/-- Loads both 16-byte halves of a 32-byte input via `ldobj Vector128<ulong>` and `Unsafe.Add`. -/
@[cil_code] def loadTwoVector128Halves : CIL.Method := {
  environment := Tests.WordFields.pairEnvironment
  code := [
    .ldarg 0, .ldobj vector128UInt64, .pop,
    .ldarg 0, .ldc_i4 1, .call unsafeAddVec128Ref {}, .ldobj vector128UInt64, .ret]
  locals := [], localKinds := [], returnsValue := true }

/-- Half-width `Vector128` loads and `Unsafe.Add` on a 32-byte readonly input view step from the
    wider `read` without hand-supplied slice or element-add facts. -/
theorem half_width_vector_loads_from_wider_read (memory : Memory) (src : Reference)
    (bytes : List (BitVec 8))
    (valid : ValidCall memory [⟨src, 32⟩] [])
    (loaded : read memory src 32 1 = .ok bytes) :
    WP (Execution (fun fuel => run [loadTwoVector128Halves] fuel 0 0
      [.readOnlyReference (.address src)] ⟨0, [], [], 0, []⟩ [] memory))
      (fun result => result.2 =
        [.scalar (.v128 (BitVec.ofNat 128 (byteNumber ((bytes.drop 16).take 16))))]) := by
  have srcFormed : form memory src = .ok src := read_reference_valid _ _ _ _ _ loaded
  cil_contract_steps [srcFormed]
  rfl

#print axioms half_width_vector_loads_from_wider_read

/-- Simple method loading and discarding a caller byref argument. -/
@[cil_code] def loadArgRefMethod : CIL.Method := {
  environment := Tests.WordFields.pairEnvironment
  code := [.ldarg 0, .pop, .ret]
  locals := [], localKinds := [], returnsValue := false }

/-- A hygienic consumer macro introducing `valid` and stepping with `cil_contract_steps`. -/
local macro "hygienic_contract_walk" : tactic =>
  `(tactic| (
    intro input valid
    cil_contract_steps []))

/-- `cil_contract_steps` discovers `ValidCall` introduced inside a hygienic macro without
    requiring `set_option hygiene false`. -/
theorem hygienic_macro_contract_steps (memory : Memory) :
    ∀ (input : Reference), ValidCall memory [pair input] [] →
      WP (Execution (fun fuel => run [loadArgRefMethod] fuel 0 0
        [.reference (.address input)] ⟨0, [], [], 0, []⟩ [] memory))
        (fun result => result.2 = []) := by
  hygienic_contract_walk
  rfl

#print axioms hygienic_macro_contract_steps

/-- Synthetic `Unsafe.AsRef<uint64>(ref uint64)` call reference. -/
private def unsafeAsRefUInt64 : CIL.Extraction.MethodRef :=
  let word := CIL.Extraction.TypeExpr.primitive .uint64
  { owner := CIL.Extraction.unsafeOwner, name := name!"AsRef", hasThis := false,
    genericArity := 1, methodArguments := [word], parameters := [.byref word],
    returnType := .byref word }

/-- Takes the address of field `word1` of an output struct, passes it through `Unsafe.AsRef`, and
    stores a word there. -/
@[cil_code] def storeLimbThroughAsRef : CIL.Method := {
  environment := Tests.WordFields.pairEnvironment
  code := [
    .ldarg 0, .ldflda Tests.WordFields.high, .call unsafeAsRefUInt64 {},
    .ldarg 1, .stind .i8, .ret]
  locals := [], localKinds := [], returnsValue := false }

/-- `call Unsafe.AsRef` over `ldflda` of a `ValidCall` output derives its field-address `form` fact
    automatically without a hand-supplied `limb_form` lemma. -/
theorem asRef_over_ldflda_of_output_in_snapshot_mode (memory : Memory) (output : Reference)
    (word : CIL.W64) (valid : ValidCall memory [] [pair output]) :
    WP (Execution (fun fuel => run [storeLimbThroughAsRef] fuel 0 0
      [.reference (.address output), .scalar (.i64 word)]
      ⟨0, [], [], 0, []⟩ [] memory))
      (fun result => result.2 = [] ∧
        read result.1 { output with offset := output.offset + 8 } 8 1 =
          .ok (numberBytes word.toNat 8)) := by
  cil_contract_steps []
  exact ⟨rfl, readback⟩

#print axioms asRef_over_ldflda_of_output_in_snapshot_mode

/-- A frameless store of both words through their field addresses. -/
@[cil_code] private def storePairThroughAsRef : CIL.Method := {
  environment := Tests.WordFields.pairEnvironment
  code := [
    .ldarg 0, .ldflda Tests.WordFields.high, .call unsafeAsRefUInt64 {},
    .ldarg 2, .stind .i8,
    .ldarg 0, .ldflda Tests.WordFields.low, .call unsafeAsRefUInt64 {},
    .ldarg 1, .stind .i8, .ret]
  locals := [], localKinds := [], returnsValue := false }

/-- Writable access suffices for both field addresses, including the one at frame entry. -/
theorem frameless_field_stores_through_asRef (caller : Memory) (output : Reference)
    (low high : CIL.W64) (formed : caller.WellFormed)
    (writable : access caller output 16 1 true = .ok ()) :
    WP (Execution (fun fuel => invoke [storePairThroughAsRef] fuel 0
      [.reference (.address output), .scalar (.i64 low), .scalar (.i64 high)] caller))
      (fun result => Confined [(output, 16)] caller result.1 ∧ result.2 = [] ∧
        read result.1 output 16 1 =
          .ok (numberBytes low.toNat 8 ++ numberBytes high.toNat 8)) := by
  have _ := formed
  have _ := writable
  cil_contract_steps []
  cil_contract_returns
#print axioms frameless_field_stores_through_asRef

/-- Helper reference for a pure `uint64 -> uint64` helper. -/
private def pureIncrementRef : CIL.Extraction.MethodRef :=
  let word := CIL.Extraction.TypeExpr.primitive .uint64
  { owner := .atom "T" "Helpers" .classType, name := name!"PureIncrement", hasThis := false,
    genericArity := 0, parameters := [word], returnType := word }

/-- Pure helper with an empty footprint returning `x + 1`. -/
private def pureIncrementContract : MethodContract (BitVec 64) (BitVec 64) where
  args x := [.scalar (.i64 x)]
  results out := [.scalar (.i64 out)]
  pre _ _ := True
  footprint _ := []
  post x _ _ out := out = x + 1

/-- Caller storing a local, calling a pure empty-footprint helper, and reading a caller input. -/
@[cil_code] def pureCallThenReadCaller : CIL.Method := {
  code := [.ldarg 0, .stloc 0, .ldloc 0, .call pureIncrementRef {}, .pop,
    .ldarg 1, .ldind .i8, .ret]
  locals := [.i64 0], localKinds := [.word64], returnsValue := true
  links := [(3, .direct 1)] }

/-- An empty-footprint (`Confined []`) call carries `MemoryBelow` and caller reads to the next
    instruction without a hand-supplied transport step. -/
theorem empty_footprint_call_carries_caller_read (memory : Memory) (h0 inRef : Reference)
    (word inputWord : BitVec 64)
    (homes : CompleteWritableHomes memory memory.nextIdentity [.word64] [.bytes .word64 h0])
    (valid : ValidCall memory [pair inRef] [])
    (callerRead : read memory inRef 8 1 = .ok (numberBytes inputWord.toNat 8))
    (hPure : pureIncrementContract.Holds [pureCallThenReadCaller, stubHelper] 1) :
    WP (Execution (fun fuel => run [pureCallThenReadCaller, stubHelper] fuel 0 0
      [.scalar (.i64 word), .reference (.address inRef)]
      ⟨0, [.bytes .word64 h0], [], 0, []⟩ [] memory))
      (fun result => result.2 = [.scalar (.i64 inputWord)]) := by
  have formed := valid.wellFormed
  have inBound : inRef.allocation < memory.nextIdentity :=
    valid.input_bound (input := pair inRef) (by simp)
  cil_contract_steps (snapshots := LocalSnapshots.empty _ _) [hPure, callerRead]
  rfl

#print axioms empty_footprint_call_carries_caller_read

/-- Helper reference taking an aggregate byref. -/
private def readAggregateRef : CIL.Extraction.MethodRef :=
  let agg := CIL.Extraction.TypeExpr.atom "T" "Agg32" .valueType
  { owner := .atom "T" "Helpers" .classType, name := name!"ReadAggregate", hasThis := false,
    genericArity := 0, parameters := [.byref agg], returnType := .void }

/-- Helper contract taking an aggregate reference whose precondition reads its 32 bytes. -/
private def readAggregateContract (bytes : List (BitVec 8)) :
    MethodContract Reference Unit where
  args ref := [.reference (.address ref)]
  results _ := []
  pre ref memory := read memory ref 32 1 = .ok bytes
  footprint _ := []
  post _ _ _ _ := True

/-- Caller taking `ldarga 0` of a homed 32-byte aggregate parameter and passing it to a callee. -/
@[cil_code] def ldargaAggregateCaller : CIL.Method := {
  code := [.ldarga 0, .call readAggregateRef {}, .ret]
  locals := [], localKinds := [], parameterHomes := [(0, .aggregate 32)], returnsValue := false
  links := [(1, .direct 1)] }

/-- `ldarga` of a homed aggregate parameter steps in snapshot mode and offers its remembered bytes
    to a callee precondition. -/
theorem ldarga_and_aggregate_param_home_read_in_snapshot_mode (memory : Memory)
    (p0 : Reference) (bytes : List (BitVec 8))
    (homes : CompleteWritableHomes memory memory.nextIdentity [.aggregate 32]
      [.bytes (.aggregate 32) p0])
    (snaps : LocalSnapshots memory [.bytes (.aggregate 32) p0]
      (knownLocals [some (.aggregate bytes)]))
    (hCallee : (readAggregateContract bytes).Holds [ldargaAggregateCaller, stubHelper] 1)
    (formed : memory.WellFormed) :
    WP (Execution (fun fuel => run [ldargaAggregateCaller, stubHelper] fuel 0 0
      [.scalar (.aggregate bytes)]
      ⟨0, [.bytes (.aggregate 32) p0], [], 0, []⟩ [] memory))
      (fun result => result.2 = []) := by
  cil_contract_steps (snapshots := snaps) [hCallee]
  rfl

#print axioms ldarga_and_aggregate_param_home_read_in_snapshot_mode

/-- Full-width `Vector256<ulong>` type expression. -/
@[cil_code] def vector256UInt64 : CIL.Extraction.TypeExpr :=
  .apply (.constructor CIL.Extraction.intrinsicsScope "System.Runtime.Intrinsics.Vector256`1")
    (.primitive .uint64)

/-- Loads a full 32-byte `Vector256<ulong>` from a readonly input reference. -/
@[cil_code] def loadFullVector256 : CIL.Method := {
  environment := Tests.WordFields.pairEnvironment
  code := [.ldarg 0, .ldobj vector256UInt64, .ret]
  locals := [], localKinds := [], returnsValue := true }

/-- A full-width `ldobj Vector256` steps directly from a matching 32-byte `read` without needing
    an explicit `loadValue_of_read` term. -/
theorem full_width_vector256_load_from_read (memory : Memory) (src : Reference)
    (bytes : List (BitVec 8))
    (valid : ValidCall memory [⟨src, 32⟩] [])
    (loaded : read memory src 32 1 = .ok bytes) :
    WP (Execution (fun fuel => run [loadFullVector256] fuel 0 0
      [.readOnlyReference (.address src)] ⟨0, [], [], 0, []⟩ [] memory))
      (fun result => result.2 = [.scalar (.v256 (BitVec.ofNat 256 (byteNumber bytes)))]) := by
  have srcFormed : form memory src = .ok src := read_reference_valid _ _ _ _ _ loaded
  cil_contract_steps [srcFormed]
  rfl

#print axioms full_width_vector256_load_from_read

/-- Writes a `Vector256<ulong>` into an output via `stobj`, then stores and reloads a local. -/
@[cil_code] def stobjOutputThenStloc : CIL.Method := {
  environment := Tests.WordFields.pairEnvironment
  code := [.ldarg 0, .ldarg 1, .stobj vector256UInt64, .ldarg 2, .stloc 0, .ldloc 0, .ret]
  locals := [.i64 0], localKinds := [.word64], returnsValue := true }

/-- After an output `stobj` in snapshot mode, `readback` has literal width 32, caller output
    `access` survives the following `stloc`, and the walk resumes cleanly at `stloc`. -/
theorem stobj_output_resumes_at_stloc_and_keeps_access (memory : Memory) (h0 outRef : Reference)
    (vec : BitVec 256) (word : BitVec 64)
    (homes : CompleteWritableHomes memory memory.nextIdentity [.word64] [.bytes .word64 h0])
    (valid : ValidCall memory [] [⟨outRef, 32⟩])
    (outAcc : access memory outRef 32 1 true = .ok ()) :
    WP (Execution (fun fuel => run [stobjOutputThenStloc] fuel 0 0
      [.reference (.address outRef), .scalar (.v256 vec), .scalar (.i64 word)]
      ⟨0, [.bytes .word64 h0], [], 0, []⟩ [] memory))
      (fun result => result.2 = [.scalar (.i64 word)] ∧
        access result.1 outRef 32 1 true = .ok ()) := by
  have formed := valid.wellFormed
  cil_contract_steps (snapshots := LocalSnapshots.empty _ _) []
  exact ⟨rfl, outAcc⟩

#print axioms stobj_output_resumes_at_stloc_and_keeps_access

/-- Helper reference writing a 32-byte aggregate result through an `out` byref. -/
private def writeAggregateOutRef : CIL.Extraction.MethodRef :=
  let agg := CIL.Extraction.TypeExpr.atom "T" "Agg32" .valueType
  { owner := .atom "T" "Helpers" .classType, name := name!"WriteAggregateOut", hasThis := false,
    genericArity := 0, parameters := [.byref agg], returnType := .void }

/-- Contract writing `expectedBytes` into an aggregate `out` home. -/
private def writeAggregateOutContract (expectedBytes : List (BitVec 8)) :
    MethodContract Reference Unit where
  args outRef := [.reference (.address outRef)]
  results _ := []
  pre outRef memory := memory.WellFormed ∧ access memory outRef 32 1 true = .ok ()
  footprint outRef := [(outRef, 32)]
  post outRef _ after _ := read after outRef 32 1 = .ok expectedBytes

/-- Operator wrapper shape (`op_LeftShift` / `op_BitwiseAnd`): passes `ldloca 0` of a 32-byte
    aggregate local to a helper, reloads local 0, and returns it by value. -/
@[cil_code] def aggregateWrapperCaller : CIL.Method := {
  code := [.ldloca 0, .call writeAggregateOutRef {}, .ldloc 0, .ret]
  locals := [.aggregate (List.replicate 32 0)], localKinds := [.aggregate 32],
  returnsValue := true, links := [(1, .direct 1)] }

/-- Minimal `Checked`-style wrapper carrying `setup : enterFrame ...` to test `.setup` discovery. -/
private structure CheckedWrapper (body : CIL.Method) (args : List Value)
    (caller entered : Memory) (frame : Frame) : Prop where
  setup : enterFrame body args caller = .ok (frame, entered)

/-- A local call writing an `.aggregate` home through `ldloca` remembers the exact readback bytes
    for the following `ldloc` and derives `frameConfined : Confined [] caller (leaveFrame ...)`
    at return without a `WP.local_call` workaround. -/
theorem aggregate_ldloca_helper_call_and_confined_closure (caller entered : Memory)
    (h0 : Reference) (expectedBytes : List (BitVec 8))
    (enter : CheckedWrapper aggregateWrapperCaller [] caller entered
      ⟨0, [.bytes (.aggregate 32) h0], [h0.allocation], 0, []⟩)
    (homes : CompleteWritableHomes entered caller.nextIdentity [.aggregate 32]
      [.bytes (.aggregate 32) h0])
    (formed : entered.WellFormed)
    (hHelper : (writeAggregateOutContract expectedBytes).Holds
      [aggregateWrapperCaller, stubHelper] 1) :
    WP (Execution (fun fuel => run [aggregateWrapperCaller, stubHelper] fuel 0 0 []
      ⟨0, [.bytes (.aggregate 32) h0], [h0.allocation], 0, []⟩ [] entered))
      (fun result => result.2 = [.scalar (.aggregate expectedBytes)] ∧
        Confined [] caller result.1) := by
  cil_contract_steps (snapshots := LocalSnapshots.empty _ _) [hHelper]
  exact ⟨rfl, frameConfined⟩

#print axioms aggregate_ldloca_helper_call_and_confined_closure

/-- Consumer-style `CallingConditions` structure bundling `ValidCall` and `StaticWorldValid`. -/
private structure TestCallingConditions (descriptors : List CIL.StaticDescriptor)
    (memory : Memory) (inputs outputs : List ArgumentView) : Prop where
  valid : ValidCall memory inputs outputs
  world : StaticWorldValid descriptors memory

/-- Constructor contract producing a 16-byte pair from one 64-bit word. -/
private def pairFromWordBytes (word : BitVec 64) : List (BitVec 8) :=
  numberBytes word.toNat 8 ++ List.replicate 8 0

private def pairCtorContract : MethodContract (Reference × BitVec 64) Unit where
  args input := [.reference (.address input.1), .scalar (.i64 input.2)]
  results _ := []
  pre input m := m.WellFormed ∧ access m input.1 16 1 true = .ok ()
  footprint input := [(input.1, 16)]
  post input _ final _ := read final input.1 16 1 = .ok (pairFromWordBytes input.2)

private theorem pairCtor_constructs :
    pairCtorContract.Constructs 16 Prod.fst fun input _ => pairFromWordBytes input.2 :=
  ⟨fun _ => rfl, fun _ _ _ _ readback => readback⟩

/-- Helper reference taking `this` and a second pair byref and returning a boolean word. -/
private def equalsPairRef : CIL.Extraction.MethodRef :=
  let pairTy := CIL.Extraction.TypeExpr.atom "T" "Pair16" .valueType
  { owner := .atom "T" "Helpers" .classType, name := name!"EqualsPair", hasThis := false,
    genericArity := 0, parameters := [.byref pairTy, .byref pairTy],
    returnType := .primitive .int32 }

/-- Equality helper whose precondition is `TestCallingConditions` over both inputs. -/
private def equalsPairContract (descriptors : List CIL.StaticDescriptor) :
    MethodContract (Reference × Reference) (BitVec 32) where
  args input := [.reference (.address input.1), .reference (.address input.2)]
  results out := [.scalar (.i32 out)]
  pre input m := TestCallingConditions descriptors m [pair input.1, pair input.2] []
  footprint _ := []
  post _ _ _ out := out = 1#32

/-- Forwarder matching `Equals(uint64)`: constructs a temporary 16-byte aggregate via `newobj`,
    stores it in local 0, and calls `EqualsPair(this, in local0)`. -/
@[cil_code] def constructAndCompareForwarder : CIL.Method := {
  code := [
    .ldarg 1, .newobj (.arity 1), .stloc 0,
    .ldarg 0, .ldloca 0, .call equalsPairRef {}, .ret]
  locals := [.aggregate (List.replicate 16 0)], localKinds := [.aggregate 16],
  returnsValue := true, links := [(1, .aggregate 1 16), (5, .direct 2)] }

/-- Directly verifies that `cil_contract_prepare` carries `world : StaticWorldValid` to the
    entered memory. -/
theorem prepare_entry_carries_static_world
    (descriptors : List CIL.StaticDescriptor) (memory : Memory) (thisRef : Reference)
    (word : BitVec 64)
    (valid : ValidCall memory [pair thisRef] [])
    (world : StaticWorldValid descriptors memory) :
    (∀ frame entered,
      enterFrame constructAndCompareForwarder
        [.reference (.address thisRef), .scalar (.i64 word)] memory = .ok (frame, entered) →
      StaticWorldValid descriptors entered →
      ∃ fuel result returned,
        run [constructAndCompareForwarder, stubHelper, stubHelper] fuel 0 0
          [.reference (.address thisRef), .scalar (.i64 word)] frame [] entered =
          .ok (result, returned) ∧
        True) →
    WP (Execution (fun fuel => invoke [constructAndCompareForwarder, stubHelper, stubHelper] fuel 0
      [.reference (.address thisRef), .scalar (.i64 word)] memory))
      (fun _ => True) := by
  intro cont
  have thisFormed : form memory thisRef = .ok thisRef :=
    valid.input_formed (input := pair thisRef) (by simp)
  cil_contract_prepare [thisFormed]
  exact cont frame entered entrySetup world

#print axioms prepare_entry_carries_static_world

/-- `constructAndCompareForwarder` with a second local initialized from a variable, so its
    initializer compatibility cannot be closed by evaluation. -/
@[cil_code] def initializedForwarder (initial : BitVec 64) : CIL.Method :=
  { constructAndCompareForwarder with
    locals := [.aggregate (List.replicate 16 0), .i64 initial],
    localKinds := [.aggregate 16, .word64] }

/-- Entry still discharges initializer compatibility through `simp` when a local's initializer
    is a variable. -/
theorem prepare_entry_symbolic_initializer
    (descriptors : List CIL.StaticDescriptor) (memory : Memory) (thisRef : Reference)
    (word initial : BitVec 64)
    (valid : ValidCall memory [pair thisRef] [])
    (world : StaticWorldValid descriptors memory) :
    (∀ frame entered,
      enterFrame (initializedForwarder initial)
        [.reference (.address thisRef), .scalar (.i64 word)] memory = .ok (frame, entered) →
      StaticWorldValid descriptors entered →
      ∃ fuel result returned,
        run [initializedForwarder initial, stubHelper, stubHelper] fuel 0 0
          [.reference (.address thisRef), .scalar (.i64 word)] frame [] entered =
          .ok (result, returned) ∧
        True) →
    WP (Execution (fun fuel => invoke [initializedForwarder initial, stubHelper, stubHelper] fuel 0
      [.reference (.address thisRef), .scalar (.i64 word)] memory))
      (fun _ => True) := by
  intro cont
  have thisFormed : form memory thisRef = .ok thisRef :=
    valid.input_formed (input := pair thisRef) (by simp)
  cil_contract_prepare [thisFormed]
  exact cont frame entered entrySetup world

#print axioms prepare_entry_symbolic_initializer

-- Concrete initializer compatibility is decided by evaluation, which entry relies on to avoid
-- unfolding the match for each local; a wrong aggregate length is rejected.
example : InitializerFits (.aggregate 16) (.aggregate (List.replicate 16 0)) := by decide
example : ¬ InitializerFits (.aggregate 16) (.aggregate (List.replicate 15 0)) := by decide

/-- Constructing a temporary into an aggregate local via `cil_contract_construct (snapshots := ..)`
    carries `LocalSnapshots`, `CompleteWritableHomes`, `ValidCall`, `StaticWorldValid`, and
    `WellFormed` across `newobj`, and discharges the callee's `TestCallingConditions` from the
    stored local's readback and caller `ValidCall`/`StaticWorldValid` automatically. -/
theorem construct_carries_state_and_discharges_calling_conditions
    (memory : Memory) (thisRef h0 : Reference) (word : BitVec 64)
    (homes : CompleteWritableHomes memory memory.nextIdentity [.aggregate 16]
      [.bytes (.aggregate 16) h0])
    (valid : ValidCall memory [pair thisRef] [])
    (world : StaticWorldValid
      (programStaticDescriptors [constructAndCompareForwarder, stubHelper, stubHelper]) memory)
    (hCtor : pairCtorContract.Holds [constructAndCompareForwarder, stubHelper, stubHelper] 1)
    (hEq : (equalsPairContract
      (programStaticDescriptors [constructAndCompareForwarder, stubHelper, stubHelper])).Holds
      [constructAndCompareForwarder, stubHelper, stubHelper] 2) :
    WP (Execution (fun fuel => run [constructAndCompareForwarder, stubHelper, stubHelper] fuel 0 0
      [.reference (.address thisRef), .scalar (.i64 word)]
      ⟨0, [.bytes (.aggregate 16) h0], [], 0, []⟩ [] memory))
      (fun result => result.2 = [.scalar (.i32 1#32)]) := by
  have hLen : (pairFromWordBytes word).length = 16 := by
    simp [pairFromWordBytes, numberBytes_length]
  cil_contract_steps (snapshots := LocalSnapshots.empty _ _) 1 []
  cil_contract_construct (snapshots := LocalSnapshots.empty _ _) hCtor pairCtor_constructs
    (fun this => (this, word)) []
  cil_contract_steps (snapshots := localSnapshots) [hEq, hLen]
  rfl

#print axioms construct_carries_state_and_discharges_calling_conditions

/-- Synthetic `Unsafe.As<T::Words, Vector128<ulong>>(ref T::Words)` call reference. -/
private def unsafeAsWordsToVec128 : CIL.Extraction.MethodRef :=
  let wordsTy := CIL.Extraction.TypeExpr.aggregate "T::Words" 0
  { owner := CIL.Extraction.unsafeOwner, name := name!"As", hasThis := false,
    genericArity := 2, methodArguments := [wordsTy, vector128UInt64],
    parameters := [.byref wordsTy], returnType := .byref vector128UInt64 }

/-- Mirrors `AddVector128`: stores a managed reference into `.root` local 0 of a named
    `bind_entry`-style frame, loads a `Vector128<ulong>` half through `Unsafe.As`, performs
    three byte-home stores, then reloads `.root` local 0 and loads a `Vector128<ulong>` from it. -/
@[cil_code] def rootRefAndAsSliceMethod : CIL.Method := {
  environment := Tests.WordFields.wordsEnvironment
  code := [
    .ldarg 1, .stloc 0,
    .ldarg 0, .call unsafeAsWordsToVec128 {}, .ldobj vector128UInt64, .stloc 1,
    .ldarg 2, .stloc 2, .ldarg 2, .stloc 3, .ldarg 2, .stloc 4,
    .ldloc 0, .call unsafeAsWordsToVec128 {}, .ldobj vector128UInt64, .pop,
    .ldloc 1, .ret]
  locals := [.nullRef, .v128 0, .i64 0, .i64 0, .i64 0]
  localKinds := [.reference, .vector128, .word64, .word64, .word64]
  returnsValue := true }

/-- Named frame definition matching the shape generated by `bind_entry`. -/
private def rootEntryFrame (h1 h2 h3 h4 : Reference) : Frame :=
  ⟨0, [.root (some .null), .bytes .vector128 h1, .bytes .word64 h2,
    .bytes .word64 h3, .bytes .word64 h4], [], 0, []⟩

/-- `stloc 0` into a `.root` slot of a named `bind_entry`-style frame, half-width `ldobj Vector128`
    through `Unsafe.As` from an `EntryMemory` + caller 32-byte `read`, and `ldloc 0` after three
    home stores all compose in one snapshot walk with zero workarounds. -/
theorem root_local_as_slice_and_reload_after_stores (caller entered : Memory)
    (leftRef rightRef h1 h2 h3 h4 : Reference) (leftBytes rightBytes : List (BitVec 8))
    (word : BitVec 64)
    (validCaller : ValidCall caller [⟨leftRef, 32⟩, ⟨rightRef, 32⟩] [])
    (entryMem : EntryMemory caller entered)
    (leftRead : read caller leftRef 32 1 = .ok leftBytes)
    (rightRead : read caller rightRef 32 1 = .ok rightBytes)
    (homes : WritableHomes entered caller.nextIdentity
      [.reference, .vector128, .word64, .word64, .word64]
      (rootEntryFrame h1 h2 h3 h4).locals) :
    WP (Execution (fun fuel => run [rootRefAndAsSliceMethod] fuel 0 0
      [.reference (.address leftRef), .reference (.address rightRef), .scalar (.i64 word)]
      (rootEntryFrame h1 h2 h3 h4) [] entered))
      (fun result =>
        result.2 = [.scalar (.v128 (BitVec.ofNat 128 (byteNumber (leftBytes.take 16))))]) := by
  have entryBelow := entryMem.kept
  have rightE : read entered rightRef 32 1 = .ok rightBytes :=
    (entryBelow.read rightRef
      (validCaller.input_bound (input := ⟨rightRef, 32⟩) (by simp)) 32 1).trans rightRead
  have validE := validCaller.after_memoryBelow entryBelow entryMem.wellFormed
  have formed := entryMem.wellFormed
  cil_contract_steps (snapshots := LocalSnapshots.empty _ _) [rightE]
  rfl

#print axioms root_local_as_slice_and_reload_after_stores

/-- 24-local method with a `.root` local at slot 0 and 23 `.word64` byte homes, exercising
    linear snapshot stepping even when a `LoopFrame` is in scope. -/
@[cil_code] def twentyFourLocalMethod : CIL.Method := {
  code := [
    .ldarg 0, .stloc 0,
    .ldarg 1, .stloc 1, .ldarg 1, .stloc 2, .ldarg 1, .stloc 3, .ldarg 1, .stloc 4,
    .ldarg 1, .stloc 5, .ldarg 1, .stloc 6, .ldarg 1, .stloc 7, .ldarg 1, .stloc 8,
    .ldloc 0, .pop, .ldloc 1, .pop, .ldloc 8, .ret]
  locals := .nullRef :: List.replicate 23 (.i64 0)
  localKinds := .reference :: List.replicate 23 .word64
  returnsValue := true }

/-- A 24-local body with a `.root` local and a `LoopFrame` in scope steps linearly in snapshot
    mode without regenerating per-slot `LoopFrame` loads after every store. -/
theorem twenty_four_local_root_walk_with_loopframe (caller entered : Memory)
    (ref h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 :
      Reference)
    (word : BitVec 64)
    (refFormed : form entered ref = .ok ref)
    (loopFrame : LoopFrame [] caller entered
      (.reference :: List.replicate 23 .word64)
      [.root (some .null),
        .bytes .word64 h1, .bytes .word64 h2, .bytes .word64 h3, .bytes .word64 h4,
        .bytes .word64 h5, .bytes .word64 h6, .bytes .word64 h7, .bytes .word64 h8,
        .bytes .word64 h9, .bytes .word64 h10, .bytes .word64 h11, .bytes .word64 h12,
        .bytes .word64 h13, .bytes .word64 h14, .bytes .word64 h15, .bytes .word64 h16,
        .bytes .word64 h17, .bytes .word64 h18, .bytes .word64 h19, .bytes .word64 h20,
        .bytes .word64 h21, .bytes .word64 h22, .bytes .word64 h23]
      (fun _ => none)) :
    WP (Execution (fun fuel => run [twentyFourLocalMethod] fuel 0 0
      [.reference (.address ref), .scalar (.i64 word)]
      ⟨0, [.root (some .null),
        .bytes .word64 h1, .bytes .word64 h2, .bytes .word64 h3, .bytes .word64 h4,
        .bytes .word64 h5, .bytes .word64 h6, .bytes .word64 h7, .bytes .word64 h8,
        .bytes .word64 h9, .bytes .word64 h10, .bytes .word64 h11, .bytes .word64 h12,
        .bytes .word64 h13, .bytes .word64 h14, .bytes .word64 h15, .bytes .word64 h16,
        .bytes .word64 h17, .bytes .word64 h18, .bytes .word64 h19, .bytes .word64 h20,
        .bytes .word64 h21, .bytes .word64 h22, .bytes .word64 h23], [], 0, []⟩ [] entered))
      (fun result => result.2 = [.scalar (.i64 word)]) := by
  have homes := loopFrame.homes
  have formed := loopFrame.wellFormed
  cil_contract_steps (snapshots := loopFrame.snapshots) [refFormed]
  rfl

#print axioms twenty_four_local_root_walk_with_loopframe

/-- Allocating method with one `.root` local and one byte home: stores a reference into slot 0,
    writes a word into slot 1, and returns slot 1. -/
@[cil_code] def rootAndHomeWrapper : CIL.Method := {
  code := [.ldarg 0, .stloc 0, .ldarg 1, .stloc 1, .ldloc 1, .ret]
  locals := [.nullRef, .i64 0], localKinds := [.reference, .word64], returnsValue := true }

/-- Storing into a `.root` local changes `frame.locals` without changing `frame.owned`, so
    `frameConfined : Confined [] caller (leaveFrame ...)` is still derived at return. -/
theorem root_store_preserves_frameConfined (caller entered : Memory) (ref h1 : Reference)
    (word : BitVec 64)
    (enter : CheckedWrapper rootAndHomeWrapper
      [.reference (.address ref), .scalar (.i64 word)] caller entered
      ⟨0, [.root (some .null), .bytes .word64 h1], [h1.allocation], 0, []⟩)
    (homes : WritableHomes entered caller.nextIdentity [.reference, .word64]
      [.root (some .null), .bytes .word64 h1])
    (formed : entered.WellFormed)
    (refFormed : form entered ref = .ok ref) :
    WP (Execution (fun fuel => run [rootAndHomeWrapper] fuel 0 0
      [.reference (.address ref), .scalar (.i64 word)]
      ⟨0, [.root (some .null), .bytes .word64 h1], [h1.allocation], 0, []⟩ [] entered))
      (fun result => result.2 = [.scalar (.i64 word)] ∧ Confined [] caller result.1) := by
  cil_contract_steps (snapshots := LocalSnapshots.empty _ _) [refFormed]
  exact ⟨rfl, frameConfined⟩

#print axioms root_store_preserves_frameConfined

/-- When an earlier `enterFrame` hypothesis shares the same `owned` list but its entry memory
    cannot connect to the final memory, `assertFrameConfined` continues to the later matching
    setup and still derives `frameConfined`. -/
theorem frameConfined_skips_unconnected_earlier_setup (unrelatedCaller unrelatedEntered : Memory)
    (caller entered : Memory) (ref h1 : Reference) (word : BitVec 64)
    (_unrelatedSetup : enterFrame rootAndHomeWrapper
      [.reference (.address ref), .scalar (.i64 word)] unrelatedCaller =
      .ok (⟨0, [.root (some .null), .bytes .word64 h1], [h1.allocation], 0, []⟩,
        unrelatedEntered))
    (enter : CheckedWrapper rootAndHomeWrapper
      [.reference (.address ref), .scalar (.i64 word)] caller entered
      ⟨0, [.root (some .null), .bytes .word64 h1], [h1.allocation], 0, []⟩)
    (homes : WritableHomes entered caller.nextIdentity [.reference, .word64]
      [.root (some .null), .bytes .word64 h1])
    (formed : entered.WellFormed)
    (refFormed : form entered ref = .ok ref) :
    WP (Execution (fun fuel => run [rootAndHomeWrapper] fuel 0 0
      [.reference (.address ref), .scalar (.i64 word)]
      ⟨0, [.root (some .null), .bytes .word64 h1], [h1.allocation], 0, []⟩ [] entered))
      (fun result => result.2 = [.scalar (.i64 word)] ∧ Confined [] caller result.1) := by
  cil_contract_steps (snapshots := LocalSnapshots.empty _ _) [refFormed]
  exact ⟨rfl, frameConfined⟩

#print axioms frameConfined_skips_unconnected_earlier_setup

/-- An allocating method that returns its argument directly without mutating memory, so two
    `enterFrame` hypotheses sharing `(entryFrame, entered)` both satisfy `MemoryBelow.refl`. -/
@[cil_code] def returnArgInHomedFrame : CIL.Method := {
  code := [.ldarg 0, .ret]
  locals := [.i64 0], localKinds := [.word64], returnsValue := true }

/-- When two `enterFrame` hypotheses share the same entry frame and entry memory but have
    different caller memories, `assertFrameConfined` prefers the caller required by the
    postcondition's `Confined []` clause even when it appears inside a conjunction. -/
theorem frameConfined_prefers_postcondition_caller (otherCaller caller entered : Memory)
    (h1 : Reference) (word : BitVec 64)
    (_otherSetup : enterFrame returnArgInHomedFrame [.scalar (.i64 word)] otherCaller =
      .ok (⟨0, [.bytes .word64 h1], [h1.allocation], 0, []⟩, entered))
    (_callerSetup : enterFrame returnArgInHomedFrame [.scalar (.i64 word)] caller =
      .ok (⟨0, [.bytes .word64 h1], [h1.allocation], 0, []⟩, entered)) :
    WP (Execution (fun fuel => run [returnArgInHomedFrame] fuel 0 0
      [.scalar (.i64 word)]
      ⟨0, [.bytes .word64 h1], [h1.allocation], 0, []⟩ [] entered))
      (fun result => result.2 = [.scalar (.i64 word)] ∧ Confined [] caller result.1) := by
  cil_contract_steps (snapshots := LocalSnapshots.empty _ _) []
  exact ⟨rfl, frameConfined⟩

#print axioms frameConfined_prefers_postcondition_caller

/-- When the entire postcondition is `Confined [] caller result.1` and an earlier `enterFrame`
    hypothesis names a different caller memory for the same `(entryFrame, entered)`,
    `assertFrameConfined` selects the matching caller and closes the goal directly. -/
theorem frameConfined_closes_matching_postcondition_caller (otherCaller caller entered : Memory)
    (h1 : Reference) (word : BitVec 64)
    (_otherSetup : enterFrame returnArgInHomedFrame [.scalar (.i64 word)] otherCaller =
      .ok (⟨0, [.bytes .word64 h1], [h1.allocation], 0, []⟩, entered))
    (_callerSetup : enterFrame returnArgInHomedFrame [.scalar (.i64 word)] caller =
      .ok (⟨0, [.bytes .word64 h1], [h1.allocation], 0, []⟩, entered)) :
    WP (Execution (fun fuel => run [returnArgInHomedFrame] fuel 0 0
      [.scalar (.i64 word)]
      ⟨0, [.bytes .word64 h1], [h1.allocation], 0, []⟩ [] entered))
      (fun result => Confined [] caller result.1) := by
  cil_contract_steps (snapshots := LocalSnapshots.empty _ _) []

#print axioms frameConfined_closes_matching_postcondition_caller

/-- For an implication postcondition `Confined [] otherCaller result.1 → Confined [] caller
    result.1`, `assertFrameConfined` skips the premise and prefers the conclusion's caller even
    when `otherCaller`'s setup appears first. -/
theorem frameConfined_skips_implication_premise_caller (otherCaller caller entered : Memory)
    (h1 : Reference) (word : BitVec 64)
    (_otherSetup : enterFrame returnArgInHomedFrame [.scalar (.i64 word)] otherCaller =
      .ok (⟨0, [.bytes .word64 h1], [h1.allocation], 0, []⟩, entered))
    (_callerSetup : enterFrame returnArgInHomedFrame [.scalar (.i64 word)] caller =
      .ok (⟨0, [.bytes .word64 h1], [h1.allocation], 0, []⟩, entered)) :
    WP (Execution (fun fuel => run [returnArgInHomedFrame] fuel 0 0
      [.scalar (.i64 word)]
      ⟨0, [.bytes .word64 h1], [h1.allocation], 0, []⟩ [] entered))
      (fun result => Confined [] otherCaller result.1 → Confined [] caller result.1) := by
  cil_contract_steps (snapshots := LocalSnapshots.empty _ _) []
  intro _
  exact frameConfined

#print axioms frameConfined_skips_implication_premise_caller

/-- When an implication premise mentions a different `leaveFrame` term (`leaveFrame otherFrame
    otherEntered`), `assertFrameConfined` skips the premise and derives `frameConfined` for the
    returning frame in the conclusion. -/
theorem frameConfined_skips_implication_premise_leaveFrame
    (otherCaller otherEntered caller entered : Memory) (otherHome h1 : Reference)
    (word : BitVec 64)
    (_otherSetup : enterFrame returnArgInHomedFrame [.scalar (.i64 word)] otherCaller =
      .ok (⟨0, [.bytes .word64 otherHome], [otherHome.allocation], 0, []⟩, otherEntered))
    (_callerSetup : enterFrame returnArgInHomedFrame [.scalar (.i64 word)] caller =
      .ok (⟨0, [.bytes .word64 h1], [h1.allocation], 0, []⟩, entered)) :
    WP (Execution (fun fuel => run [returnArgInHomedFrame] fuel 0 0
      [.scalar (.i64 word)]
      ⟨0, [.bytes .word64 h1], [h1.allocation], 0, []⟩ [] entered))
      (fun result =>
        Confined [] otherCaller
          (leaveFrame ⟨0, [.bytes .word64 otherHome], [otherHome.allocation], 0, []⟩ otherEntered) →
        Confined [] caller result.1) := by
  cil_contract_steps (snapshots := LocalSnapshots.empty _ _) []
  intro _
  exact frameConfined

#print axioms frameConfined_skips_implication_premise_leaveFrame

/-- When the postcondition mentions a separate `run` (for example, in an implication premise),
    `assertFrameConfined` scopes its active-execution guard to the execution being stepped and
    still derives `frameConfined` after the method returns. -/
theorem frameConfined_allows_separate_run_in_postcondition (caller entered other : Memory)
    (h1 : Reference) (word : BitVec 64) (fuel : Nat) (f : Frame)
    (_callerSetup : enterFrame returnArgInHomedFrame [.scalar (.i64 word)] caller =
      .ok (⟨0, [.bytes .word64 h1], [h1.allocation], 0, []⟩, entered)) :
    WP (Execution (fun budget => run [returnArgInHomedFrame] budget 0 0
      [.scalar (.i64 word)]
      ⟨0, [.bytes .word64 h1], [h1.allocation], 0, []⟩ [] entered))
      (fun result =>
        run [returnArgInHomedFrame] fuel 0 0 [] f [] other = .ok (other, []) →
        Confined [] caller result.1) := by
  cil_contract_steps (snapshots := LocalSnapshots.empty _ _) []
  intro _
  exact frameConfined

#print axioms frameConfined_allows_separate_run_in_postcondition

/-- `SpanView.validate_of_access`, `SpanView.validate_of_read`, `SpanView.validate_reference_valid`
    and `StaticBindingValid.spanView_validate` derive span-view validity and reference formation
    without consumer boilerplate, and snapshot stores transport `SpanView.validate` across
    `MemoryBelow`. -/
theorem span_view_validate_library_lemmas (memory : Memory) (reference : Reference)
    (descriptor : CIL.StaticDescriptor) (formed : memory.WellFormed)
    (ready : access memory reference (16 * 1) 1 false = .ok ())
    (binding : StaticBindingValid memory descriptor reference)
    (lengthOk : descriptor.bytes.length < 2 ^ 31) :
    SpanView.validate ⟨.address reference, 16, 1, false⟩ memory = .ok () ∧
    form memory reference = .ok reference ∧
    SpanView.validate ⟨.address reference, descriptor.bytes.length, 1, false⟩ memory = .ok () := by
  have viewValid := SpanView.validate_of_access (writable := false) formed ready (by decide)
    (by decide)
  exact ⟨viewValid, SpanView.validate_reference_valid viewValid (by decide),
    binding.spanView_validate formed lengthOk⟩

#print axioms span_view_validate_library_lemmas

/-- A local store in snapshot mode transports a caller `SpanView.validate` hypothesis across
    `MemoryBelow` automatically. -/
theorem snapshot_store_carries_spanView_validate (memory : Memory) (h0 tableRef : Reference)
    (word : BitVec 64)
    (homes : CompleteWritableHomes memory memory.nextIdentity [.word64] [.bytes .word64 h0])
    (formed : memory.WellFormed)
    (tableOld : tableRef.allocation < memory.nextIdentity)
    (tableView : SpanView.validate ⟨.address tableRef, 512, 1, false⟩ memory = .ok ()) :
    WP (Execution (fun fuel => run
      [{ code := [.ldarg 0, .stloc 0, .ldloc 0, .ret],
         locals := [.i64 0], localKinds := [.word64], returnsValue := true }]
      fuel 0 0 [.scalar (.i64 word)]
      ⟨0, [.bytes .word64 h0], [], 0, []⟩ [] memory))
      (fun result => result.2 = [.scalar (.i64 word)] ∧
        SpanView.validate ⟨.address tableRef, 512, 1, false⟩ result.1 = .ok ()) := by
  cil_contract_steps (snapshots := LocalSnapshots.empty _ _) []
  exact ⟨rfl, tableView⟩

#print axioms snapshot_store_carries_spanView_validate

/-- Method storing a `Vector256<ulong>` to an output reference via `stobj` and immediately
    reloading it via `ldobj`. -/
@[cil_code] def stobjThenLdobjVec256 : CIL.Method := {
  environment := Tests.WordFields.pairEnvironment
  code := [.ldarg 0, .ldarg 1, .stobj vector256UInt64,
           .ldarg 0, .ldobj vector256UInt64, .ret]
  locals := [], localKinds := [], returnsValue := true }

/-- `stobj Vector256` followed by `ldobj Vector256` returns the stored vector directly (`x`)
    instead of leaving an unreduced `BitVec.ofNat 256 (byteNumber (numberBytes x.toNat 32))`. -/
theorem stobj_then_ldobj_vector256_returns_vector_directly (memory : Memory) (output : Reference)
    (v : BitVec 256) (valid : ValidCall memory [] [⟨output, 32⟩]) :
    WP (Execution (fun fuel => run [stobjThenLdobjVec256] fuel 0 0
      [.reference (.address output), .scalar (.v256 v)]
      ⟨0, [], [], 0, []⟩ [] memory))
      (fun result => result.2 = [.scalar (.v256 v)]) := by
  cil_contract_steps []
  rfl

#print axioms stobj_then_ldobj_vector256_returns_vector_directly

/-- Sample 4-byte RVA static table descriptor. -/
private def rvaTableField : CIL.Extraction.FieldRef := {
  owner := .atom "T" "Tables" .classType
  name := name!"Lookup"
  index := 0
  type := .primitive .byte }

@[cil_code] private def rvaTableDescriptor : CIL.StaticDescriptor := {
  identity := 42
  field := rvaTableField
  bytes := [1#8, 2#8, 3#8, 4#8]
  initializer := none
  scalar := none
  alignment := 1
  opaqueValue := false }

/-- `ReadOnlySpan<byte>(void*, int)` constructor reference. -/
private def readOnlyByteSpanType : CIL.Extraction.TypeExpr :=
  .apply (.constructor CIL.Extraction.runtimeScope "System.ReadOnlySpan`1") (.primitive .byte)

private def readOnlyByteSpanCtor : CIL.Extraction.MethodRef := {
  owner := readOnlyByteSpanType
  name := name!".ctor"
  hasThis := true
  genericArity := 0
  parameters := [.pointer .void, .primitive .int32]
  returnType := .void }

/-- Getter returning a `ReadOnlySpan<byte>` over RVA static data via `ldsflda` + `newobj`. -/
@[cil_code] def rvaSpanGetter : CIL.Method := {
  code := [.ldsflda rvaTableField, .ldc_i4 4, .newobj readOnlyByteSpanCtor, .ret]
  locals := [], localKinds := [], returnsValue := true
  staticSites := [(0, rvaTableDescriptor)] }

/-- `cil_contract_steps` steps `ldsflda`, `ldc_i4`, `newobj ReadOnlySpan<byte>(void*, int)`, and
    `ret` in one call from `StaticWorldValid`, deriving `SpanView.validate` automatically. -/
theorem ldsflda_static_span_getter_steps_automatically (memory : Memory)
    (formed : memory.WellFormed)
    (world : StaticWorldValid [rvaTableDescriptor] memory) :
    WP (Execution (fun fuel => invoke [rvaSpanGetter] fuel 0 [] memory))
      (fun result => ∃ r,
        result.2 = [.bufferSpan ⟨.address r, 4, 1, false⟩] ∧
        SpanView.validate ⟨.address r, 4, 1, false⟩ result.1 = .ok () ∧
        StaticWorldValid [rvaTableDescriptor] result.1) := by
  cil_contract_steps []
  exact ⟨_, rfl, by assumption, by assumption⟩

#print axioms ldsflda_static_span_getter_steps_automatically

/-- Snapshot-mode `cil_contract_steps` also steps `ldsflda` and carries `LocalSnapshots` and
    `WritableHomes` across `staticReference_preserves_memory_below`. -/
theorem ldsflda_static_span_getter_in_snapshot_mode (memory : Memory) (h0 : Reference)
    (word : BitVec 64)
    (homes : CompleteWritableHomes memory memory.nextIdentity [.word64] [.bytes .word64 h0])
    (formed : memory.WellFormed)
    (world : StaticWorldValid [rvaTableDescriptor] memory) :
    WP (Execution (fun fuel => run
      [{ code := [.ldarg 0, .stloc 0, .ldsflda rvaTableField, .ldc_i4 4,
                  .newobj readOnlyByteSpanCtor, .pop, .ldloc 0, .ret],
         locals := [.i64 0], localKinds := [.word64], returnsValue := true,
         staticSites := [(2, rvaTableDescriptor)] }]
      fuel 0 0 [.scalar (.i64 word)]
      ⟨0, [.bytes .word64 h0], [], 0, []⟩ [] memory))
      (fun result => result.2 = [.scalar (.i64 word)] ∧
        StaticWorldValid [rvaTableDescriptor] result.1) := by
  cil_contract_steps (snapshots := LocalSnapshots.empty _ _) []
  exact ⟨rfl, by assumption⟩

#print axioms ldsflda_static_span_getter_in_snapshot_mode

/-- 512-byte static lookup descriptor (exercising `List.cons` depth 512 under default
    `maxRecDepth`). -/
private def wideLookupBytes : List (BitVec 8) := List.replicate 512 7#8

private def wideLookupDescriptor : CIL.StaticDescriptor := {
  identity := 99
  field := rvaTableField
  bytes := wideLookupBytes
  initializer := none
  scalar := none
  alignment := 1
  opaqueValue := false }

private def getLookupRef : CIL.Extraction.MethodRef := {
  owner := .atom "T" "Tables" .classType
  name := name!"get_BroadcastLookup"
  hasThis := false
  genericArity := 0
  parameters := []
  returnType := readOnlyByteSpanType }

/-- Contract for a 0-argument getter returning a 512-byte `.bufferSpan` with `StaticWorldValid`
    and a 512-byte `read` postcondition. -/
private def wideLookupContract : MethodContract Unit Reference where
  args _ := []
  results r := [.bufferSpan ⟨.address r, 512, 1, false⟩]
  pre _ m := m.WellFormed ∧ StaticWorldValid [wideLookupDescriptor] m
  footprint _ := []
  post _ _ after r :=
    SpanView.validate ⟨.address r, 512, 1, false⟩ after = .ok () ∧
    read after r 512 1 = .ok wideLookupBytes ∧
    StaticWorldValid [wideLookupDescriptor] after

@[cil_code] def wideLookupCaller : CIL.Method := {
  code := [.ldarg 0, .stloc 0, .call getLookupRef {}, .pop, .ldloc 0, .ret]
  locals := [.i64 0], localKinds := [.word64], returnsValue := true
  links := [(2, .direct 1)] }

/-- Composing a 512-byte static-table getter `Holds` directly inside snapshot-mode
    `cil_contract_steps` completes at default `maxRecDepth` without `whnf` timeouts. -/
theorem wide_static_table_getter_holds_in_snapshot_mode (memory : Memory) (h0 : Reference)
    (word : BitVec 64)
    (homes : CompleteWritableHomes memory memory.nextIdentity [.word64] [.bytes .word64 h0])
    (formed : memory.WellFormed)
    (world : StaticWorldValid [wideLookupDescriptor] memory)
    (hGetter : wideLookupContract.Holds [wideLookupCaller, stubHelper] 1) :
    WP (Execution (fun fuel => run [wideLookupCaller, stubHelper] fuel 0 0
      [.scalar (.i64 word)] ⟨0, [.bytes .word64 h0], [], 0, []⟩ [] memory))
      (fun result => result.2 = [.scalar (.i64 word)] ∧
        StaticWorldValid [wideLookupDescriptor] result.1) := by
  cil_contract_steps (snapshots := LocalSnapshots.empty _ _) [hGetter]
  exact ⟨rfl, world⟩

#print axioms wide_static_table_getter_holds_in_snapshot_mode

/-- Method reading both 16-byte `Vector128<ulong>` halves of a 32-byte input via `Unsafe.As` and
    `Unsafe.Add(ref, 1)` after storing a local. -/
private def unsafeAsVec128 : CIL.Extraction.MethodRef := {
  owner := CIL.Extraction.unsafeOwner
  name := name!"As"
  hasThis := false
  genericArity := 2
  parameters := [.byref (.primitive .uint64)]
  returnType := .byref vector128UInt64
  methodArguments := [.primitive .uint64, vector128UInt64] }

private def unsafeAddVec128 : CIL.Extraction.MethodRef := {
  owner := CIL.Extraction.unsafeOwner
  name := name!"Add"
  hasThis := false
  genericArity := 1
  parameters := [.byref vector128UInt64, .primitive .int32]
  returnType := .byref vector128UInt64
  methodArguments := [vector128UInt64] }

@[cil_code] def loadBothVec128Halves : CIL.Method := {
  environment := Tests.WordFields.pairEnvironment
  code := [.ldarg 1, .stloc 0,
           .ldarg 0, .call unsafeAsVec128 {}, .ldobj vector128UInt64, .pop,
           .ldarg 0, .call unsafeAsVec128 {}, .ldc_i4 1, .call unsafeAddVec128 {},
           .ldobj vector128UInt64, .ret]
  locals := [.i64 0], localKinds := [.word64], returnsValue := true }

/-- Both 16-byte `Vector128<ulong>` halves of a 32-byte input step automatically after a local
    store even when `EntryMemory` and `ValidCall` are introduced via untyped `have`s. -/
theorem vector128_half_reads_of_32byte_input_with_untyped_have (caller entered : Memory)
    (src h0 : Reference) (word : BitVec 64) (bytes : List (BitVec 8))
    (valid : ValidCall caller [⟨src, 32⟩] [])
    (entryMem : EntryMemory caller entered)
    (homes : CompleteWritableHomes entered caller.nextIdentity [.word64] [.bytes .word64 h0])
    (loaded : read caller src 32 1 = .ok bytes) :
    WP (Execution (fun fuel => run [loadBothVec128Halves] fuel 0 0
      [.readOnlyReference (.address src), .scalar (.i64 word)]
      ⟨0, [.bytes .word64 h0], [], 0, []⟩ [] entered))
      (fun result => result.2 = [.scalar (.v128
        (BitVec.ofNat 128 (byteNumber ((bytes.drop 16).take 16))))]) := by
  have formed := entryMem.wellFormed
  have callerValid := valid
  cil_contract_steps (snapshots := LocalSnapshots.empty _ _) []
  rfl

#print axioms vector128_half_reads_of_32byte_input_with_untyped_have

/-- `ldflda` at offset 0 (`this.offset + 0`) followed by `Unsafe.AsRef` derives `form` at
    `{ output with offset := output.offset + 0 }` without needing an extra user fact. -/
@[cil_code] def storeLimbZeroThroughAsRef : CIL.Method := {
  environment := Tests.WordFields.pairEnvironment
  code := [.ldarg 0, .ldflda Tests.WordFields.low, .call unsafeAsRefUInt64 {},
           .ldarg 1, .stind .i8, .ret]
  locals := [], localKinds := [], returnsValue := false }

theorem asRef_over_ldflda_offset_zero (memory : Memory) (output : Reference) (word : CIL.W64)
    (valid : ValidCall memory [] [pair output]) :
    WP (Execution (fun fuel => run [storeLimbZeroThroughAsRef] fuel 0 0
      [.reference (.address output), .scalar (.i64 word)]
      ⟨0, [], [], 0, []⟩ [] memory))
      (fun result => result.2 = [] ∧
        read result.1 { output with offset := output.offset + 0 } 8 1 =
          .ok (numberBytes word.toNat 8)) := by
  cil_contract_steps []
  exact ⟨rfl, readback⟩

#print axioms asRef_over_ldflda_offset_zero

/-- Passing `valid.after_enterFrame enter.setup` inline in `cil_contract_steps [...]` asserts it
    so output address/store preparation sees the entered `ValidCall`. -/
theorem inline_validCall_term_in_fact_list (caller entered : Memory) (output : Reference)
    (word : CIL.W64) (valid : ValidCall caller [] [pair output])
    (setup : enterFrame storeLimbZeroThroughAsRef
      [.reference (.address output), .scalar (.i64 word)] caller =
      .ok (⟨0, [], [], 0, []⟩, entered)) :
    WP (Execution (fun fuel => run [storeLimbZeroThroughAsRef] fuel 0 0
      [.reference (.address output), .scalar (.i64 word)]
      ⟨0, [], [], 0, []⟩ [] entered))
      (fun result => result.2 = [] ∧
        read result.1 { output with offset := output.offset + 0 } 8 1 =
          .ok (numberBytes word.toNat 8)) := by
  cil_contract_steps [valid.after_enterFrame setup]
  exact ⟨rfl, readback⟩

#print axioms inline_validCall_term_in_fact_list

/-- `MemoryMarshal.GetReference` on a `.bufferSpan` with `SpanView.validate` derives `form` via
    `SpanView.validate_reference_valid` without requiring a separate `read_reference_valid`. -/
private def byteGetRef : CIL.Extraction.MethodRef := {
  owner := .atom CIL.Extraction.runtimeScope "System.Runtime.InteropServices.MemoryMarshal"
    .classType
  name := name!"GetReference"
  hasThis := false
  genericArity := 1
  methodArguments := [.primitive .byte]
  parameters := [readOnlyByteSpanType]
  returnType := .byref (.primitive .byte) }

@[cil_code] def readFirstByteOfSpan : CIL.Method := {
  code := [.ldarg 0, .call byteGetRef {}, .ldind .i8, .ret]
  locals := [], localKinds := [], returnsValue := true }

theorem getReference_from_spanView_without_read_reference_valid (memory : Memory)
    (tableRef : Reference) (word : BitVec 64)
    (viewValid : SpanView.validate ⟨.address tableRef, 512, 1, false⟩ memory = .ok ())
    (loaded : read memory tableRef 8 1 = .ok (numberBytes word.toNat 8)) :
    WP (Execution (fun fuel => run [readFirstByteOfSpan] fuel 0 0
      [.bufferSpan ⟨.address tableRef, 512, 1, false⟩]
      ⟨0, [], [], 0, []⟩ [] memory))
      (fun result => result.2 = [.scalar (.i64 word)]) := by
  cil_contract_steps [viewValid, loaded]
  rfl

#print axioms getReference_from_spanView_without_read_reference_valid

/-- Non-snapshot `ldarga` on a by-value aggregate copy derives `form` from `read_reference_valid`
    automatically. -/
@[cil_code] def ldargaByValueCopy : CIL.Method := {
  code := [.ldarga 0, .ldind .i8, .ret]
  locals := [], localKinds := [], parameterHomes := [(0, .aggregate 16)], returnsValue := true }

theorem ldarga_by_value_copy_derives_form_from_read (memory : Memory) (copyHome : Reference)
    (word : BitVec 64)
    (loaded : read memory copyHome 8 1 = .ok (numberBytes word.toNat 8)) :
    WP (Execution (fun fuel => run [ldargaByValueCopy] fuel 0 0
      [.scalar (.aggregate (numberBytes word.toNat 8 ++ numberBytes 0 8))]
      ⟨0, [.bytes (.aggregate 16) copyHome], [], 0, []⟩ [] memory))
      (fun result => result.2 = [.scalar (.i64 word)]) := by
  cil_contract_steps [loaded]
  rfl

#print axioms ldarga_by_value_copy_derives_form_from_read

/-- Consumer-style `limbStore` / `wordContract` precondition definition: `WellFormed` and 8-byte
    write access to an offset inside a wider output buffer. -/
private def limbStorePre (target : Reference) (memory : Memory) : Prop :=
  memory.WellFormed ∧ access memory target 8 1 true = .ok ()

private def limbStoreContract : MethodContract (Reference × CIL.W64) Unit where
  args input := [.reference (.address input.1), .scalar (.i64 input.2)]
  results _ := []
  pre input m := limbStorePre input.1 m
  footprint input := [(input.1, 8)]
  post input _ after _ := read after input.1 8 1 = .ok (numberBytes input.2.toNat 8)

@[cil_code] def callLimbStoreAfterPrivateStore : CIL.Method := {
  code := [.ldarg 0, .stloc 0, .ldarg 1, .ldloc 0, .call writeHomeHelperRef {}, .ldloc 0, .ret]
  locals := [.i64 0], localKinds := [.word64], returnsValue := true
  links := [(4, .direct 1)] }

/-- A stored-word callee whose precondition unfolds through a consumer `def` (`limbStorePre`) is
    discharged automatically from a carried `ValidCall` output view after private stores. -/
theorem stored_word_callee_pre_discharged_after_private_store (memory : Memory)
    (h0 output : Reference) (word : CIL.W64)
    (homes : CompleteWritableHomes memory memory.nextIdentity [.word64] [.bytes .word64 h0])
    (valid : ValidCall memory [] [pair output])
    (hLimb : limbStoreContract.Holds [callLimbStoreAfterPrivateStore, stubHelper] 1) :
    WP (Execution (fun fuel => run [callLimbStoreAfterPrivateStore, stubHelper] fuel 0 0
      [.scalar (.i64 word), .reference (.address output)]
      ⟨0, [.bytes .word64 h0], [], 0, []⟩ [] memory))
      (fun result => result.2 = [.scalar (.i64 word)]) := by
  have formed := valid.wellFormed
  cil_contract_steps (snapshots := LocalSnapshots.empty _ _) [hLimb]
  rfl

#print axioms stored_word_callee_pre_discharged_after_private_store

/-- Contract taking an extra readable input view (such as a by-value copy) alongside a caller
    input view, plus a writable local home output and `StaticWorldValid`. -/
private def extraInputAndHomeOutputContract (descriptors : List CIL.StaticDescriptor) :
    MethodContract (Reference × Reference × Reference) Unit where
  args input := [
    .reference (.address input.1),
    .reference (.address input.2.1),
    .reference (.address input.2.2)]
  results _ := []
  pre input m :=
    TestCallingConditions descriptors m [pair input.1, pair input.2.1] [pair input.2.2]
  footprint input := [(input.2.2, 16)]
  post input _ after _ := read after input.2.2 16 1 = .ok (numberBytes 99 16)

private def threeRefHelperRef : CIL.Extraction.MethodRef :=
  let word := CIL.Extraction.TypeExpr.primitive .uint64
  { owner := .atom "T" "Helpers" .classType, name := name!"ThreeRef", hasThis := false,
    genericArity := 0, parameters := [.byref word, .byref word, .byref word], returnType := .void }

@[cil_code] def callWithExtraInputAndHomeOutput : CIL.Method := {
  code := [.ldarg 0, .ldarg 1, .ldloca 0, .call threeRefHelperRef {}, .ret]
  locals := [.aggregate (numberBytes 0 16)], localKinds := [.aggregate 16], returnsValue := false
  links := [(3, .direct 1)] }

/-- `cilContractApply` assembles `CallingConditions` from a caller `ValidCall` (via
    `ValidCall.after_enterFrame`), an extra readable input (`read`), a writable local home output
    (`WritableHomes`), and `StaticWorldValid` (via `enterFrame_preserves_static_world`). -/
theorem calling_conditions_extra_input_home_output_and_static_world
    (descriptors : List CIL.StaticDescriptor) (caller entered : Memory)
    (inRef copyRef outHome : Reference)
    (copyBytes : List (BitVec 8))
    (setup : enterFrame callWithExtraInputAndHomeOutput
      [.reference (.address inRef), .reference (.address copyRef)] caller =
      .ok (⟨0, [.bytes (.aggregate 16) outHome], [outHome.allocation], 0, []⟩, entered))
    (valid : ValidCall caller [pair inRef] [])
    (world : StaticWorldValid descriptors caller)
    (homes : WritableHomes entered caller.nextIdentity [.aggregate 16]
      [.bytes (.aggregate 16) outHome])
    (copyRead : read entered copyRef 16 1 = .ok copyBytes)
    (hHelper : (extraInputAndHomeOutputContract descriptors).Holds
      [callWithExtraInputAndHomeOutput, stubHelper] 1) :
    WP (Execution (fun fuel => run [callWithExtraInputAndHomeOutput, stubHelper] fuel 0 0
      [.reference (.address inRef), .reference (.address copyRef)]
      ⟨0, [.bytes (.aggregate 16) outHome], [outHome.allocation], 0, []⟩ [] entered))
      (fun result => result.2 = []) := by
  have inForm : form entered inRef = .ok inRef :=
    (valid.after_enterFrame setup).input_formed (pair inRef) (by simp)
  have copyForm := read_reference_valid _ _ _ _ _ copyRead
  cil_contract_steps (snapshots := LocalSnapshots.empty _ _) [hHelper, inForm, copyForm]
  rfl

#print axioms calling_conditions_extra_input_home_output_and_static_world

/-- When `ValidCall` is stated only at `caller` (not manually transported to `entered`), stepping
    across a private local store still discharges a stored-word callee's precondition at the
    post-store memory by chaining `enterFrame_preserves_caller_memory` and `localBelow`. -/
theorem stored_word_callee_pre_discharged_from_caller_valid_after_store
    (caller entered : Memory) (outRef h0 : Reference) (word : CIL.W64)
    (setup : enterFrame callLimbStoreAfterPrivateStore
      [.scalar (.i64 word), .reference (.address outRef)] caller =
      .ok (⟨0, [.bytes .word64 h0], [h0.allocation], 0, []⟩, entered))
    (homes : CompleteWritableHomes entered caller.nextIdentity [.word64] [.bytes .word64 h0])
    (valid : ValidCall caller [] [⟨outRef, 32⟩])
    (hLimb : limbStoreContract.Holds [callLimbStoreAfterPrivateStore, stubHelper] 1) :
    WP (Execution (fun fuel => run [callLimbStoreAfterPrivateStore, stubHelper] fuel 0 0
      [.scalar (.i64 word), .reference (.address outRef)]
      ⟨0, [.bytes .word64 h0], [h0.allocation], 0, []⟩ [] entered))
      (fun result => result.2 = [.scalar (.i64 word)]) := by
  have formed := enterFrame_preserves_wellFormed _ _ _ _ _ valid.wellFormed setup
  have outForm : form entered outRef = .ok outRef :=
    (valid.after_enterFrame setup).output_formed ⟨outRef, 32⟩ (by simp)
  cil_contract_steps (snapshots := LocalSnapshots.empty _ _) [hLimb, outForm]
  rfl

#print axioms stored_word_callee_pre_discharged_from_caller_valid_after_store

/-- `Unsafe.AsRef` at offset 8 continues past an earlier narrower 4-byte view at the same base
    reference to find the covering 16-byte output view. -/
theorem asRef_continues_past_narrow_view_to_wider_view (memory : Memory) (output : Reference)
    (word : CIL.W64) (valid : ValidCall memory [] [⟨output, 4⟩, pair output]) :
    WP (Execution (fun fuel => run [storeLimbThroughAsRef] fuel 0 0
      [.reference (.address output), .scalar (.i64 word)]
      ⟨0, [], [], 0, []⟩ [] memory))
      (fun result => result.2 = [] ∧
        read result.1 { output with offset := output.offset + 8 } 8 1 =
          .ok (numberBytes word.toNat 8)) := by
  cil_contract_steps []
  exact ⟨rfl, readback⟩

#print axioms asRef_continues_past_narrow_view_to_wider_view

/-- Universe-polymorphic consumer `Prop` structure parameterized by `α : Type u`. -/
private structure PolyCallingConditions.{u} (α : Type u)
    (descriptors : List CIL.StaticDescriptor) (memory : Memory)
    (inputs outputs : List ArgumentView) (_witness : α) : Prop where
  valid : ValidCall memory inputs outputs
  world : StaticWorldValid descriptors memory

/-- Contract whose precondition is a universe-polymorphic `Prop` structure instantiated at
    `CIL.W32`. -/
private def polyPreContract (descriptors : List CIL.StaticDescriptor) :
    MethodContract (Reference × CIL.W32) CIL.W32 where
  args input := [.reference (.address input.1), .scalar (.i32 input.2)]
  results out := [.scalar (.i32 out)]
  pre input m := PolyCallingConditions CIL.W32 descriptors m [pair input.1] [] input.2
  footprint _ := []
  post input _ _ out := out = input.2

/-- Caller forwarding a reference and `W32` to a contract with a universe-polymorphic `Prop`
    structure precondition. -/
@[cil_code] def polyPreCaller : CIL.Method := {
  code := [.ldarg 0, .ldarg 1, .call equalsPairRef {}, .ret]
  locals := [], localKinds := [], returnsValue := true, links := [(2, .direct 1)] }

/-- Contract stepping splits universe-polymorphic `Prop` structures by preserving the target's
    universe levels when applying the structure constructor. -/
theorem universe_polymorphic_prop_structure_precondition
    (descriptors : List CIL.StaticDescriptor) (memory : Memory) (ref : Reference)
    (tag : CIL.W32)
    (valid : ValidCall memory [pair ref] [])
    (world : StaticWorldValid descriptors memory)
    (hCallee : (polyPreContract descriptors).Holds [polyPreCaller, stubHelper] 1) :
    WP (Execution (fun fuel => run [polyPreCaller, stubHelper] fuel 0 0
      [.reference (.address ref), .scalar (.i32 tag)] ⟨0, [], [], 0, []⟩ [] memory))
      (fun result => result.2 = [.scalar (.i32 tag)]) := by
  cil_contract_steps [hCallee]
  rfl

#print axioms universe_polymorphic_prop_structure_precondition

/-- Pure helper contract with an empty footprint taking a 64-bit word. -/
private def purePairContract : MethodContract CIL.W64 CIL.W64 where
  args x := [.scalar (.i64 x)]
  results r := [.scalar (.i64 r)]
  pre _ _ := True
  footprint _ := []
  post x _ _ r := r = x + 1

private def purePairRef : CIL.Extraction.MethodRef :=
  { owner := .atom "T" "Helpers" .classType, name := name!"PurePair", hasThis := false,
    genericArity := 0, parameters := [.primitive .uint64], returnType := .primitive .uint64 }

@[cil_code] def callPureThenLoadInput : CIL.Method := {
  code := [.ldarg 1, .call purePairRef {}, .pop, .ldarg 0, .ldind .i8, .ret]
  locals := [.i64 0], localKinds := [.word64], returnsValue := true
  links := [(1, .direct 1)] }

/-- An empty-footprint call carries both an entered `ValidCall` (whose memory differs from the
    caller's watermark) via `ValidCall.after_confined` and entered reads via `Confined.read_apart`,
    allowing subsequent `ldarg; ldind.i8` loads to step automatically. -/
theorem empty_footprint_call_carries_entered_validCall
    (caller entered : Memory) (inRef h0 : Reference) (word carry : CIL.W64)
    (homes : CompleteWritableHomes entered caller.nextIdentity [.word64] [.bytes .word64 h0])
    (validIn : ValidCall entered [pair inRef] [])
    (carryIn : read entered inRef 8 1 = .ok (numberBytes carry.toNat 8))
    (hPure : purePairContract.Holds [callPureThenLoadInput, stubHelper] 1) :
    WP (Execution (fun fuel => run [callPureThenLoadInput, stubHelper] fuel 0 0
      [.reference (.address inRef), .scalar (.i64 word)]
      ⟨0, [.bytes .word64 h0], [h0.allocation], 0, []⟩ [] entered))
      (fun result => result.2 = [.scalar (.i64 carry)]) := by
  cil_contract_steps (snapshots := LocalSnapshots.empty _ _) [hPure, carryIn]
  have _ : ValidCall entered [pair inRef] [] := validIn
  have _ : ValidCall called [pair inRef] [] := by assumption
  rfl

#print axioms empty_footprint_call_carries_entered_validCall

/-- Aggregate readback after a helper call works directly from `LoopFrame` without manually
    extracting `have homes := context.homes` or `have formed := context.wellFormed`. -/
theorem loopFrame_aggregate_readback_without_manual_homes (caller entered : Memory)
    (h0 : Reference) (expectedBytes : List (BitVec 8))
    (context : LoopFrame [] caller entered [.aggregate 32]
      [.bytes (.aggregate 32) h0] (fun _ => none))
    (hHelper : (writeAggregateOutContract expectedBytes).Holds
      [aggregateWrapperCaller, stubHelper] 1) :
    WP (Execution (fun fuel => run [aggregateWrapperCaller, stubHelper] fuel 0 0 []
      ⟨0, [.bytes (.aggregate 32) h0], [h0.allocation], 0, []⟩ [] entered))
      (fun result => result.2 = [.scalar (.aggregate expectedBytes)]) := by
  cil_contract_steps (snapshots := LocalSnapshots.empty _ _) [hHelper]
  rfl

#print axioms loopFrame_aggregate_readback_without_manual_homes

@[cil_code] def callAggregateThenRet : CIL.Method := {
  code := [.call writeAggregateOutRef {}, .ret]
  locals := [.aggregate (List.replicate 32 0)], localKinds := [.aggregate 32],
  returnsValue := false, links := [(0, .direct 1)] }

/-- `cil_contract_call` discovers `Memory.WellFormed` and reference `form` facts from `LoopFrame`
    without needing manual `have := context.wellFormed` or `homeFormed` hypotheses. -/
theorem cil_contract_call_discovers_loopFrame_wellFormed_and_form (caller entered : Memory)
    (h0 : Reference) (expectedBytes : List (BitVec 8))
    (context : LoopFrame [] caller entered [.aggregate 32]
      [.bytes (.aggregate 32) h0] (fun _ => none))
    (hHelper : (writeAggregateOutContract expectedBytes).Holds
      [callAggregateThenRet, stubHelper] 1) :
    WP (Execution (fun fuel => run [callAggregateThenRet, stubHelper] fuel 0 0 []
      ⟨0, [.bytes (.aggregate 32) h0], [h0.allocation], 0, []⟩
      [.reference (.address h0)] entered))
      (fun result => result.2 = []) := by
  cil_contract_call hHelper h0 []
  intro _ _ _
  cil_contract_steps []
  rfl

#print axioms cil_contract_call_discovers_loopFrame_wellFormed_and_form

/-- `cil_contract_call` reports the stopped pc, opcode, and missing `form` fact instead of
    `` `simp` made no progress `` when a reference argument lacks formation evidence. -/
theorem cil_contract_call_reports_missing_form_diagnostic (memory : Memory) (r : Reference)
    (expectedBytes : List (BitVec 8))
    (hHelper : (writeAggregateOutContract expectedBytes).Holds
      [aggregateWrapperCaller, stubHelper] 1) :
    WP (Execution (fun fuel => run [aggregateWrapperCaller, stubHelper] fuel 0 1 []
      ⟨0, [], [], 0, []⟩ [.reference (.address r)] memory))
      (fun _ => True) → True := by
  intro _
  have check : ¬ True → WP (Execution (fun fuel => run [aggregateWrapperCaller, stubHelper]
      fuel 0 1 [] ⟨0, [], [], 0, []⟩ [.reference (.address r)] memory)) (fun _ => True) := by
    intro hFalse
    have _ := hHelper
    fail_if_success cil_contract_call hHelper r []
    exact False.elim (hFalse trivial)
  trivial

#print axioms cil_contract_call_reports_missing_form_diagnostic

@[cil_code] def branchTargetBody : CIL.Method := {
  code := [.ldc_i4 0, .ldc_i4 7, .ret]
  locals := [], localKinds := [], returnsValue := true }

/-- Closed `ite` branch pcs left after `split` (both `¬ 1#32 = 0#32` and `¬ True`) fold
    automatically in snapshot and contract stepping without manual `simp`. -/
theorem literal_branch_pc_folds_without_manual_simp (memory : Memory) :
    WP (Execution (fun fuel => run [branchTargetBody] fuel 0
      (if ¬ (1#32 = 0#32) then 1 else 0) [] ⟨0, [], [], 0, []⟩ [] memory))
      (fun result => result.2 = [.scalar (.i32 7#32)]) ∧
    WP (Execution (fun fuel => run [branchTargetBody] fuel 0
      (if ¬ True then 0 else 1) [] ⟨0, [], [], 0, []⟩ [] memory))
      (fun result => result.2 = [.scalar (.i32 7#32)]) := by
  constructor
  · cil_contract_steps (snapshots := LocalSnapshots.empty _ _) []
    rfl
  · cil_contract_steps (snapshots := LocalSnapshots.empty _ _) []
    rfl

#print axioms literal_branch_pc_folds_without_manual_simp

private structure ZipFinishInput where
  sum : CIL.Vector.V256
  extra : CIL.W64

private def zipFinishContract : MethodContract ZipFinishInput CIL.W64 where
  args input := [.scalar (.v256 input.sum), .scalar (.i64 input.extra)]
  results r := [.scalar (.i64 r)]
  pre _ m := m.WellFormed
  footprint _ := []
  post input _ _ r := r = CIL.Vector.lane64 input.sum 0 + input.extra

private def zipFinishRef : CIL.Extraction.MethodRef :=
  { owner := .atom "T" "Helpers" .classType, name := name!"ZipFinish", hasThis := false,
    genericArity := 0, parameters := [.primitive .uint64, .primitive .uint64],
    returnType := .primitive .uint64 }

@[cil_code] def callZipFinish : CIL.Method := {
  code := [.call zipFinishRef {}, .ret]
  locals := [], localKinds := [], returnsValue := true
  links := [(0, .direct 1)] }

/-- Composing a structure-input contract keeps `CIL.Vector.zip256` syntactically folded in the
    resulting `CallResult` rather than unfolding it into `lane64` concatenations. -/
theorem callResult_keeps_zip256_folded_in_structure_input (memory : Memory)
    (x y : CIL.Vector.V256) (w : CIL.W64) (formed : memory.WellFormed)
    (hFinish : zipFinishContract.Holds [callZipFinish, stubHelper] 1) :
    WP (Execution (fun fuel => run [callZipFinish, stubHelper] fuel 0 0 []
      ⟨0, [], [], 0, []⟩
      [.scalar (.i64 w), .scalar (.v256 (CIL.Vector.zip256 (· + ·) x y))] memory))
      (fun result => result.2 =
        [.scalar (.i64 (CIL.Vector.lane64 (CIL.Vector.zip256 (· + ·) x y) 0 + w))]) := by
  cil_contract_steps 1 [hFinish]
  -- Confirm syntactically (not merely definitionally) that `zip256` stayed folded in `call`.
  run_tac Lean.Elab.Tactic.withMainContext do
    let decl := (← Lean.MonadLCtx.getLCtx).findFromUserName? `call |>.get!
    let ty ← Lean.instantiateMVars decl.type
    unless (ty.find? (·.isConstOf ``CIL.Vector.zip256)).isSome do
      throwError "Expected `CIL.Vector.zip256` to remain folded in `call : {ty}`"
  cil_contract_steps [hFinish]
  rfl

#print axioms callResult_keeps_zip256_folded_in_structure_input

@[cil_code] def ldlocaThenStlocThenCall : CIL.Method := {
  code := [.ldloca 0, .ldarg 0, .stloc 1, .call writeAggregateOutRef {}, .ldloc 0, .ret]
  locals := [.aggregate (List.replicate 32 0), .i64 0],
  localKinds := [.aggregate 32, .word64], returnsValue := true,
  links := [(3, .direct 1)] }

/-- A `homeFormed` fact created by `ldloca 0` is retained across an intervening private `stloc 1`
    so the subsequent helper call receiving local 0's address steps automatically. -/
theorem homeFormed_retained_across_stloc_and_call (caller entered : Memory)
    (h0 h1 : Reference) (word : CIL.W64) (expectedBytes : List (BitVec 8))
    (homes : CompleteWritableHomes entered caller.nextIdentity [.aggregate 32, .word64]
      [.bytes (.aggregate 32) h0, .bytes .word64 h1])
    (formed : entered.WellFormed)
    (hHelper : (writeAggregateOutContract expectedBytes).Holds
      [ldlocaThenStlocThenCall, stubHelper] 1) :
    WP (Execution (fun fuel => run [ldlocaThenStlocThenCall, stubHelper] fuel 0 0
      [.scalar (.i64 word)]
      ⟨0, [.bytes (.aggregate 32) h0, .bytes .word64 h1],
        [h0.allocation, h1.allocation], 0, []⟩ [] entered))
      (fun result => result.2 = [.scalar (.aggregate expectedBytes)]) := by
  cil_contract_steps (snapshots := LocalSnapshots.empty _ _) [hHelper]
  rfl

#print axioms homeFormed_retained_across_stloc_and_call

/-- `ldsflda` advances past an earlier `StaticWorldValid` at the same memory that does not contain
    the target descriptor and selects the later matching world. -/
theorem ldsflda_static_span_getter_skips_non_matching_static_world (memory : Memory)
    (formed : memory.WellFormed)
    (_emptyWorld : StaticWorldValid [] memory)
    (world : StaticWorldValid [rvaTableDescriptor] memory) :
    WP (Execution (fun fuel => invoke [rvaSpanGetter] fuel 0 [] memory))
      (fun result => ∃ r,
        result.2 = [.bufferSpan ⟨.address r, 4, 1, false⟩] ∧
        SpanView.validate ⟨.address r, 4, 1, false⟩ result.1 = .ok () ∧
        StaticWorldValid [rvaTableDescriptor] result.1) := by
  cil_contract_steps []
  exact ⟨_, rfl, by assumption, by assumption⟩

#print axioms ldsflda_static_span_getter_skips_non_matching_static_world

/-- Method returning `MemoryMarshal.GetReference` of a `ReadOnlySpan<byte>` argument directly. -/
@[cil_code] def returnSpanReference : CIL.Method := {
  code := [.ldarg 0, .call byteGetRef {}, .ret]
  locals := [], localKinds := [], returnsValue := true }

/-- `MemoryMarshal.GetReference` on a symbolic-length `ReadOnlySpan<byte>` derives `form` from
    `SpanView.validate` and `0 < length`, and retains that `form` proof for the following `ret`. -/
theorem getReference_symbolic_length_span_steps_through_ret (memory : Memory)
    (baseRef : Reference) (length : Nat) (hn : 0 < length)
    (viewValid : SpanView.validate ⟨.address baseRef, length, 1, false⟩ memory = .ok ()) :
    WP (Execution (fun fuel => invoke [returnSpanReference] fuel 0
      [.bufferSpan ⟨.address baseRef, length, 1, false⟩] memory))
      (fun result => result.2 = [.readOnlyReference (.address baseRef)]) := by
  cil_contract_steps [viewValid]
  rfl

#print axioms getReference_symbolic_length_span_steps_through_ret

/-- When an earlier `SpanView.validate` for the same base reference lacks a positivity proof,
    `deriveFormFromContext` continues to a later view whose length is provably positive. -/
theorem getReference_continues_past_unproved_positivity_span_view (memory : Memory)
    (baseRef : Reference) (unknownLen length : Nat) (hn : 0 < length)
    (_unproved : SpanView.validate ⟨.address baseRef, unknownLen, 1, false⟩ memory = .ok ())
    (viewValid : SpanView.validate ⟨.address baseRef, length, 1, false⟩ memory = .ok ()) :
    WP (Execution (fun fuel => run [returnSpanReference] fuel 0 0
      [.bufferSpan ⟨.address baseRef, length, 1, false⟩]
      ⟨0, [], [], 0, []⟩ [] memory))
      (fun result => result.2 = [.readOnlyReference (.address baseRef)]) := by
  cil_contract_steps [viewValid]
  rfl

#print axioms getReference_continues_past_unproved_positivity_span_view

/-- Getter taking the address of the field at offset 8 and returning `Unsafe.AsRef` of it. -/
@[cil_code] def returnHighFieldAsRef : CIL.Method := {
  environment := Tests.WordFields.pairEnvironment
  code := [.ldarg 0, .ldflda Tests.WordFields.high, .call unsafeAsRefUInt64 {}, .ret]
  locals := [], localKinds := [], returnsValue := true }

/-- `Unsafe.AsRef` over `ldflda` at offset 8 registers its derived `form` proof for the stack
    reference as `cilOutputFact` so a following `ret` closes automatically. -/
theorem ldflda_high_asRef_steps_through_ret (memory : Memory) (output : Reference)
    (valid : ValidCall memory [] [⟨output, 16⟩]) :
    WP (Execution (fun fuel => run [returnHighFieldAsRef] fuel 0 0
      [.reference (.address output)] ⟨0, [], [], 0, []⟩ [] memory))
      (fun result => result.2 =
        [.reference (.address { output with offset := output.offset + 8 })]) := by
  cil_contract_steps []
  rfl

#print axioms ldflda_high_asRef_steps_through_ret

/-- Store the first argument in four locals, then twice add the second argument to each. -/
@[cil_code] def updateFourLocals : CIL.Method := {
  locals := [.i64 0, .i64 0, .i64 0, .i64 0]
  localKinds := [.word64, .word64, .word64, .word64], returnsValue := true
  code := [.ldarg 0, .stloc 0, .ldarg 0, .stloc 1, .ldarg 0, .stloc 2, .ldarg 0, .stloc 3, .ldloc 0,
    .ldarg 1, .add, .stloc 0, .ldloc 1, .ldarg 1, .add, .stloc 1, .ldloc 2, .ldarg 1, .add,
    .stloc 2, .ldloc 3, .ldarg 1, .add, .stloc 3, .ldloc 0, .ldarg 1, .add, .stloc 0,
    .ldloc 1, .ldarg 1, .add, .stloc 1, .ldloc 2, .ldarg 1, .add, .stloc 2, .ldloc 3,
    .ldarg 1, .add, .stloc 3, .ldloc 0, .ret] }

-- 42 steps, twelve of them stores, at a budget of 270 each, which the performance
-- documentation states.
set_option maxHeartbeats 11340 in
/-- A snapshot walk over stores to four locals keeps within its budget per step. -/
theorem snapshot_walk_budget (memory : Memory) (slots : List LocalSlot) (boundary : Nat)
    (homes : CompleteWritableHomes memory boundary updateFourLocals.localKinds slots)
    (inputs outputs : List ArgumentView) (valid : ValidCall memory inputs outputs)
    (left right : CIL.W64) :
    WP (Execution (fun fuel => run [updateFourLocals] fuel 0 0
      [.scalar (.i64 left), .scalar (.i64 right)]
      { activation := 0, locals := slots, owned := [] } [] memory))
      (fun result => result.2 = [.scalar (.i64 (left + right + right))]) := by
  have formed := valid.wellFormed
  have preserved := MemoryBelow.refl boundary memory
  have authority := (MemoryBelow.refl memory.nextIdentity memory).accessBelow
  have snapshots := LocalSnapshots.empty memory slots
  cil_contract_steps (snapshots := snapshots) []
  exact rfl

#print axioms snapshot_walk_budget

end Tests.LocalSnapshotSteps
