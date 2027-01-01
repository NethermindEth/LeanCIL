import CIL.Safety.MethodContract
import CIL.Safety.ConstructSetup
import CIL.Safety.ConstructComposition

/-!
# Constructor contracts

Applies a constructor's `MethodContract` at a fetched `newobj` without stepping through the
constructor body. `MethodContract.Constructs` says what the contract must promise about the
constructed bytes, `ConstructStorage` is what `newobj` guarantees about the storage it hands
over, and the `cil_contract_construct` tactic applies `run_newobj_aggregate_of_contract` in a
consumer proof.
-/

namespace CIL.Safety

/-- `c` contracts a void constructor whose `post` reads back all `size` bytes at `this` as
    `value`. -/
structure MethodContract.Constructs {Input Output : Type} (c : MethodContract Input Output)
    (size : Fin (2^64)) (this : Input → Reference) (value : Input → Output → List (BitVec 8)) :
    Prop where
  void : ∀ out, c.results out = []
  readback : ∀ input initial final out, c.post input initial final out →
    read final (this input) size 1 = .ok (value input out)

/-- Storage `newobj` hands its constructor: all `size` bytes zeroed, readable and writable,
    above `memory`. -/
structure ConstructStorage (memory updated : Memory) (temporary : Reference) (size : Nat) :
    Prop where
  zeroed : read updated temporary size 1 = .ok (List.replicate size 0)
  writable : access updated temporary size 1 true = .ok ()
  preserved : MemoryBelow memory.nextIdentity memory updated
  fresh : temporary.allocation = memory.nextIdentity
  formed : updated.WellFormed

/-- Allocation identity bound for `omega` and freshness checks. -/
theorem ConstructStorage.fresh_le {memory updated : Memory} {temporary : Reference} {size : Nat}
    (storage : ConstructStorage memory updated temporary size) :
    memory.nextIdentity ≤ temporary.allocation :=
  Nat.le_of_eq storage.fresh.symm

/-- Standard single-output `ValidCall` for a constructor's fresh zeroed storage. -/
theorem ConstructStorage.validCall {memory updated : Memory} {temporary : Reference} {size : Nat}
    (storage : ConstructStorage memory updated temporary size) :
    ValidCall updated [] [⟨temporary, size⟩] where
  wellFormed := storage.formed
  readable _ member := nomatch member
  writable view member := by
    simp only [List.mem_singleton] at member
    subst member
    exact storage.writable

#print axioms ConstructStorage.validCall

/-- Allocation identity strictly below the post-`newobj` watermark. -/
theorem ConstructStorage.fresh_lt {memory updated : Memory} {temporary : Reference} {size : Nat}
    (storage : ConstructStorage memory updated temporary size) :
    temporary.allocation < updated.nextIdentity :=
  storage.formed.access_bound storage.writable

/-- Allocating the temporary advances the memory's allocation watermark. -/
theorem ConstructStorage.grown {memory updated : Memory} {temporary : Reference} {size : Nat}
    (storage : ConstructStorage memory updated temporary size) :
    memory.nextIdentity ≤ updated.nextIdentity := by
  have bound := storage.fresh_lt
  rw [storage.fresh] at bound
  exact Nat.le_of_lt bound

/-- A constructor's footprint, seen from the caller's memory before `newobj` allocated its
    storage. -/
theorem ConstructStorage.confined {memory updated final : Memory} {temporary : Reference}
    {size : Nat} {footprint : List (Reference × Nat)}
    (storage : ConstructStorage memory updated temporary size)
    (framed : Confined footprint updated final) : Confined footprint memory final :=
  (Confined.ofMemoryBelow storage.preserved (Nat.le_refl _) storage.grown).trans framed

/-- A constructor confined to its temporary changes no caller-visible storage. -/
theorem ConstructStorage.confined_nil {memory updated final : Memory} {temporary : Reference}
    {size : Nat} (storage : ConstructStorage memory updated temporary size)
    (framed : Confined [(temporary, size)] updated final) : Confined [] memory final :=
  (storage.confined framed).forget_fresh (fresh := [(temporary, size)])
    (by simp [storage.fresh])

/-- Access to a caller allocation survives `newobj` and a constructor confined to its temporary. -/
theorem ConstructStorage.after_construct_access {memory updated final : Memory}
    {temporary target : Reference} {size width alignment : Nat} {writing : Bool}
    (storage : ConstructStorage memory updated temporary size)
    (framed : Confined [(temporary, size)] updated final)
    (ready : access memory target width alignment writing = .ok ())
    (old : target.allocation < memory.nextIdentity) :
    access final target width alignment writing = .ok () :=
  ((storage.confined_nil framed).nil_memoryBelow.access target old width alignment writing).trans
    ready

/-- Formation of a caller reference survives `newobj` and a constructor confined to its
    temporary. -/
theorem ConstructStorage.after_construct_form {memory updated final : Memory}
    {temporary target : Reference} {size : Nat}
    (storage : ConstructStorage memory updated temporary size)
    (framed : Confined [(temporary, size)] updated final)
    (formedTarget : form memory target = .ok target)
    (old : target.allocation < memory.nextIdentity) :
    form final target = .ok target :=
  ((storage.confined_nil framed).nil_memoryBelow.form target old).trans formedTarget

/-- Prepending a `newobj` temporary allocation to `frame.owned` preserves freshness above any
    earlier watermark `watermark ≤ memory.nextIdentity`. -/
theorem ConstructStorage.owned_fresh_cons {memory updated : Memory} {temporary : Reference}
    {size watermark : Nat} {frame : Frame}
    (storage : ConstructStorage memory updated temporary size)
    (grown : watermark ≤ memory.nextIdentity)
    (ownedFresh : ∀ id ∈ frame.owned, watermark ≤ id) :
    ∀ id ∈ ({ frame with owned := temporary.allocation :: frame.owned } : Frame).owned,
      watermark ≤ id :=
  owned_fresh_list_cons (Nat.le_trans grown storage.fresh_le) ownedFresh

/-- After a write of constructed bytes into a caller output `output` (already stepped via
    `cil_contract_steps`), retiring the frame owning `temporary` and any other fresh allocations
    yields confinement to `[(output, size)]` relative to `caller` and readback after
    `leaveFrame`. -/
theorem ConstructStorage.after_write_leaveFrame {caller memory updated final stored : Memory}
    {temporary output : Reference} {size : Nat} {bytes : List (BitVec 8)} {frame : Frame}
    (entryBelow : MemoryBelow caller.nextIdentity caller memory)
    (entryGrows : caller.nextIdentity ≤ memory.nextIdentity)
    (storage : ConstructStorage memory updated temporary size)
    (framed : Confined [(temporary, size)] updated final)
    (written : write final output bytes 1 = .ok stored)
    (old : output.allocation < caller.nextIdentity)
    (sized : bytes.length = size)
    (ownedFresh : ∀ id ∈ frame.owned, caller.nextIdentity ≤ id) :
    Confined [(output, size)] caller
      (leaveFrame { frame with owned := temporary.allocation :: frame.owned } stored) ∧
    read (leaveFrame { frame with owned := temporary.allocation :: frame.owned } stored)
      output size 1 = .ok bytes := by
  have entryConfined : Confined [] caller memory :=
    Confined.of_memoryBelow entryBelow entryGrows
  have beforeWrite : Confined [] caller final :=
    entryConfined.trans (storage.confined_nil framed)
  have confinedAll : Confined [(output, size)] caller stored :=
    (beforeWrite.widen (fun _ h => nomatch h)).trans
      (Confined.write written (by simp [sized]))
  have allFresh := storage.owned_fresh_cons entryGrows ownedFresh
  have confinedLeft := confinedAll.after_leaveFrame allFresh
  have readStored : read stored output size 1 = .ok bytes := by
    simpa only [sized] using write_readback _ _ _ _ _ written
  have exitBelow := leaveFrame_preserves_memory_below
    { frame with owned := temporary.allocation :: frame.owned } stored _ allFresh
  exact ⟨confinedLeft, (exitBelow.read output old size 1).trans readStored⟩

/-- Specialization of `ConstructStorage.after_write_leaveFrame` when construction starts directly
    in `caller` memory (no intervening entry or local writes). -/
theorem ConstructStorage.after_write_leaveFrame_self {memory updated final stored : Memory}
    {temporary output : Reference} {size : Nat} {bytes : List (BitVec 8)} {frame : Frame}
    (storage : ConstructStorage memory updated temporary size)
    (framed : Confined [(temporary, size)] updated final)
    (written : write final output bytes 1 = .ok stored)
    (old : output.allocation < memory.nextIdentity)
    (sized : bytes.length = size)
    (ownedFresh : ∀ id ∈ frame.owned, memory.nextIdentity ≤ id) :
    Confined [(output, size)] memory
      (leaveFrame { frame with owned := temporary.allocation :: frame.owned } stored) ∧
    read (leaveFrame { frame with owned := temporary.allocation :: frame.owned } stored)
      output size 1 = .ok bytes :=
  storage.after_write_leaveFrame (MemoryBelow.refl memory.nextIdentity memory) (Nat.le_refl _)
    framed written old sized ownedFresh

/-- Store constructed bytes into a caller output and retire the frame owning `temporary` and
    any other fresh allocations: yields the write at `final`, output formation, confinement to
    `[(output, size)]`, and readback after `leaveFrame`. -/
theorem ConstructStorage.store_output {memory updated final : Memory}
    {temporary output : Reference} {size : Nat} {bytes : List (BitVec 8)} {frame : Frame}
    (storage : ConstructStorage memory updated temporary size)
    (framed : Confined [(temporary, size)] updated final)
    (writable : access memory output size 1 true = .ok ())
    (old : output.allocation < memory.nextIdentity)
    (sized : bytes.length = size)
    (ownedFresh : ∀ id ∈ frame.owned, memory.nextIdentity ≤ id) :
    ∃ stored,
      write final output bytes 1 = .ok stored ∧
      form final output = .ok output ∧
      Confined [(output, size)] memory
        (leaveFrame { frame with owned := temporary.allocation :: frame.owned } stored) ∧
      read (leaveFrame { frame with owned := temporary.allocation :: frame.owned } stored)
        output size 1 = .ok bytes := by
  have readyFinal := storage.after_construct_access framed writable old
  obtain ⟨stored, written⟩ :=
    write_succeeds (bytes := bytes) (by simpa only [sized] using readyFinal)
  have formedOut := access_reference_valid _ _ _ _ _ readyFinal
  have ⟨confinedLeft, readLeft⟩ :=
    storage.after_write_leaveFrame_self framed written old sized ownedFresh
  exact ⟨stored, written, formedOut, confinedLeft, readLeft⟩

#print axioms ConstructStorage.fresh_le
#print axioms ConstructStorage.fresh_lt
#print axioms ConstructStorage.grown
#print axioms ConstructStorage.confined_nil
#print axioms ConstructStorage.after_construct_access
#print axioms ConstructStorage.after_construct_form
#print axioms ConstructStorage.owned_fresh_cons
#print axioms ConstructStorage.after_write_leaveFrame
#print axioms ConstructStorage.after_write_leaveFrame_self
#print axioms ConstructStorage.store_output

/-- Compose a fetched constructor through its contract: it returns void, and the continuation
    resumes on the read-back value. -/
theorem run_construct_of_contract {Input Output : Type} {c : MethodContract Input Output}
    {program : CIL.Program} {method pc callee : Nat} {size : Fin (2^64)} {body : CIL.Method}
    {op : CIL.Instruction} {args stack arguments rest : List Value}
    {frame constructedFrame : Frame} {temporary : Reference} {memory updated : Memory}
    {this : Input → Reference}
    {value : Input → Output → List (BitVec 8)} {post : Memory → List Value → Prop}
    (holds : c.Holds program callee) (constructs : c.Constructs size this value) (input : Input)
    (methodFound : program[method]? = some body) (instructionFound : body.code[pc]? = some op)
    (stepped : step body op pc args frame stack memory =
      .ok (.construct callee arguments rest constructedFrame temporary (.aggregate size) updated))
    (located : this input = temporary) (encoded : arguments = c.args input)
    (permitted : c.pre input updated)
    (continuation : ∀ final out,
      CallResult c program callee input updated final out →
      ∃ fuel result returned,
        run program fuel method (pc + 1) args constructedFrame
          (.scalar (.aggregate (value input out)) :: rest) final = .ok (result, returned) ∧
        post result returned) :
    ∃ fuel result returned,
      run program fuel method pc args frame stack memory = .ok (result, returned) ∧
        post result returned := by
  subst encoded
  obtain ⟨final, out, call⟩ := holds.result input permitted
  have invoked := call.invoked
  rw [constructs.void out] at invoked
  have readback := constructs.readback _ _ _ _ call.post
  rw [located] at readback
  obtain ⟨parentFuel, result, values, resumed, finished⟩ := continuation final out call
  obtain ⟨fuel, composed⟩ :=
    run_construct_exists methodFound instructionFound stepped invoked
      (load_local_aggregate_of_read readback) ⟨parentFuel, resumed⟩
  exact ⟨fuel, result, values, composed, finished⟩

/-- A successful construction from a well-formed memory returns a well-formed memory and keeps
    the static world and catalog agreement. -/
theorem construct_frame_invariants {program : CIL.Program} {method pc callee fuel : Nat}
    {body : CIL.Method} {op : CIL.Instruction} {args stack arguments rest values : List Value}
    {frame constructedFrame : Frame} {temporary : Reference} {kind : CIL.LocalKind}
    {memory updated final : Memory}
    (methodFound : program[method]? = some body) (instructionFound : body.code[pc]? = some op)
    (stepped : step body op pc args frame stack memory =
      .ok (.construct callee arguments rest constructedFrame temporary kind updated))
    (formed : memory.WellFormed) (issued : frame.activation ≤ memory.nextIdentity)
    (invoked : invoke program fuel callee arguments updated = .ok (final, values)) :
    FrameInvariants program memory final := by
  have constructed : ProgramStep program method pc args frame stack memory
      (.construct callee arguments rest constructedFrame temporary kind updated) :=
    ⟨body, op, methodFound, instructionFound, stepped⟩
  have entered : updated.WellFormed :=
    programStep_preserves_wellFormed _ _ _ _ _ _ _ _ formed constructed issued
  exact {
    formed := invoke_preserves_wellFormed _ _ _ _ _ _ _ entered invoked
    staticWorld := fun world => invoke_preserves_static_world _ _ _ _ _ _ _ entered
      (programStep_preserves_static_world constructed formed world) invoked
    classes := fun _ sites consistent => invoke_preserves_classes sites
      (programStep_preserves_classes sites consistent constructed) invoked }

/-- `run_construct_of_contract` from a well-formed memory: the continuation also receives the
    frame invariants. -/
theorem run_construct_of_contract_formed {Input Output : Type} {c : MethodContract Input Output}
    {program : CIL.Program} {method pc callee : Nat} {size : Fin (2^64)} {body : CIL.Method}
    {op : CIL.Instruction} {args stack arguments rest : List Value}
    {frame constructedFrame : Frame} {temporary : Reference} {memory updated : Memory}
    {this : Input → Reference}
    {value : Input → Output → List (BitVec 8)} {post : Memory → List Value → Prop}
    (holds : c.Holds program callee) (constructs : c.Constructs size this value) (input : Input)
    (methodFound : program[method]? = some body) (instructionFound : body.code[pc]? = some op)
    (stepped : step body op pc args frame stack memory =
      .ok (.construct callee arguments rest constructedFrame temporary (.aggregate size) updated))
    (located : this input = temporary) (encoded : arguments = c.args input)
    (permitted : c.pre input updated)
    (formed : memory.WellFormed) (issued : frame.activation ≤ memory.nextIdentity)
    (continuation : ∀ final out,
      CallResult c program callee input updated final out →
      FrameInvariants program memory final →
      ∃ fuel result returned,
        run program fuel method (pc + 1) args constructedFrame
          (.scalar (.aggregate (value input out)) :: rest) final = .ok (result, returned) ∧
        post result returned) :
    ∃ fuel result returned,
      run program fuel method pc args frame stack memory = .ok (result, returned) ∧
        post result returned := by
  subst encoded
  exact run_construct_of_contract holds constructs input methodFound instructionFound stepped
    located rfl permitted fun final out call => call.invoked.elim fun _ invoked =>
      continuation final out call
        (construct_frame_invariants methodFound instructionFound stepped formed issued invoked)

/-- Construct at a fetched `newobj` under an `.aggregate` link from its constructor's contract
    alone; `input` names the fresh storage `newobj` zeroes. -/
theorem run_newobj_aggregate_of_contract {Input Output : Type} {c : MethodContract Input Output}
    {program : CIL.Program} {method pc callee : Nat} {constructor : CIL.Extraction.MethodRef}
    {size : Fin (2^64)}
    {body : CIL.Method} {args stack arguments : List Value} {frame : Frame} {memory : Memory}
    {this : Input → Reference} {value : Input → Output → List (BitVec 8)}
    {post : Memory → List Value → Prop}
    (holds : c.Holds program callee) (constructs : c.Constructs size this value)
    (input : Reference → Input)
    (methodFound : program[method]? = some body)
    (instructionFound : body.code[pc]? = some (.newobj constructor))
    (linked : body.linkAt pc = some (.aggregate callee size))
    (positive : 0 < size.val) (formed : memory.WellFormed)
    (issued : frame.activation ≤ memory.nextIdentity)
    (enough : constructor.parameters.length ≤ stack.length)
    (checked : (stack.take constructor.parameters.length).reverse.mapM (checkedValue memory) =
      .ok arguments)
    (located : ∀ temporary, this (input temporary) = temporary)
    (encoded : ∀ temporary,
      c.args (input temporary) = .reference (.address temporary) :: arguments)
    (permitted : ∀ temporary updated, ConstructStorage memory updated temporary size →
      c.pre (input temporary) updated)
    (continuation : ∀ temporary updated final out, ConstructStorage memory updated temporary size →
      CallResult c program callee (input temporary) updated final out →
      FrameInvariants program memory final →
      ∃ fuel result returned,
        run program fuel method (pc + 1) args
          { frame with owned := temporary.allocation :: frame.owned }
          (.scalar (.aggregate (value (input temporary) out)) ::
            stack.drop constructor.parameters.length) final =
            .ok (result, returned) ∧
        post result returned)
    (known : arguments.any Value.hasUnspecified = false := by cil_known_arguments) :
    ∃ fuel result returned,
      run program fuel method pc args frame stack memory = .ok (result, returned) ∧
        post result returned := by
  have same := (checkedValues_valid _ _ _ checked).1
  have length : arguments.length = constructor.parameters.length := by
    rw [same, List.length_reverse, List.length_take, Nat.min_eq_left enough]
  have split : arguments.reverse ++ stack.drop constructor.parameters.length = stack := by
    rw [same, List.reverse_reverse, List.take_append_drop]
  rw [same] at checked
  obtain ⟨temporary, updated, stepped, zeroed, writable, preserved, fresh⟩ :=
    step_newobj_aggregate (body := body) (pc := pc) (constructor := constructor) size positive
      linked args arguments (stack.drop constructor.parameters.length) frame memory formed
      length.symm (by rw [same]; exact checked) known
  rw [split] at stepped
  have entered : updated.WellFormed := programStep_preserves_wellFormed _ _ _ _ _ _ _ _ formed
    ⟨body, _, methodFound, instructionFound, stepped⟩ issued
  have storage : ConstructStorage memory updated temporary size :=
    ⟨zeroed, writable, preserved, fresh, entered⟩
  refine run_construct_of_contract_formed holds constructs (input temporary) methodFound
    instructionFound stepped (located temporary) (encoded temporary).symm
    (permitted temporary updated storage) formed issued ?_
  exact fun final out => continuation temporary updated final out storage

#print axioms ConstructStorage.confined
#print axioms run_construct_of_contract
#print axioms construct_frame_invariants
#print axioms run_construct_of_contract_formed
#print axioms run_newobj_aggregate_of_contract

/-- Little-endian byte concatenation of a list of 64-bit words. -/
def sequentialWordBytes (words : List CIL.W64) : List (BitVec 8) :=
  words.flatMap fun word => numberBytes word.toNat 8

@[simp] theorem sequentialWordBytes_nil : sequentialWordBytes [] = [] := rfl

@[simp] theorem sequentialWordBytes_cons (word : CIL.W64) (rest : List CIL.W64) :
    sequentialWordBytes (word :: rest) = numberBytes word.toNat 8 ++ sequentialWordBytes rest :=
  rfl

@[simp] theorem sequentialWordBytes_length (words : List CIL.W64) :
    (sequentialWordBytes words).length = 8 * words.length := by
  induction words with
  | nil => rfl
  | cons word rest ih =>
    simp only [sequentialWordBytes_cons, List.length_append, numberBytes_length, ih,
      List.length_cons]
    omega

/-- The field-store instruction sequence `ldarg 0; ldarg (start + i); stfld fields[i]` for a
    sequential word-field constructor. -/
def wordFieldsStoreCode : List CIL.Extraction.FieldRef → Nat → List CIL.Instruction
  | [], _ => []
  | field :: rest, argIndex =>
    .ldarg 0 :: .ldarg argIndex :: .stfld field :: wordFieldsStoreCode rest (argIndex + 1)

/-- The body of a constructor that assigns each 64-bit word field in order and returns. -/
def wordFieldsConstructorCode (fields : List CIL.Extraction.FieldRef) : List CIL.Instruction :=
  wordFieldsStoreCode fields 1 ++ [.ret]

/-- Generic contract for a constructor that assigns `count` sequential 8-byte word fields in
    order on `this`, writing `8 * count` bytes. -/
def wordFieldsContract (count : Nat) : MethodContract (Reference × List CIL.W64) Unit where
  args input := .reference (.address input.1) :: input.2.map fun word => .scalar (.i64 word)
  results _ := []
  pre input memory :=
    input.2.length = count ∧ memory.WellFormed ∧
      access memory input.1 (8 * count) 1 true = .ok ()
  footprint input := [(input.1, 8 * count)]
  post input _ final _ :=
    read final input.1 (8 * count) 1 = .ok (sequentialWordBytes input.2)

/-- `wordFieldsContract` satisfies `MethodContract.Constructs` at `8 * count` bytes. -/
theorem wordFieldsContract_constructs (count : Nat) (sized : 8 * count < 2 ^ 64) :
    (wordFieldsContract count).Constructs ⟨8 * count, sized⟩ Prod.fst
      fun input _ => sequentialWordBytes input.2 :=
  ⟨fun _ => rfl, fun _ _ _ _ readback => readback⟩

/-- Structural witness that `body` is an allocating-free constructor assigning each 8-byte field
    of `fields` in order at offsets `0, 8, ..., 8 * (fields.length - 1)`. -/
structure SequentialWordFields (body : CIL.Method) (fields : List CIL.Extraction.FieldRef) :
    Prop where
  nonempty : fields ≠ []
  code : body.code = wordFieldsConstructorCode fields
  locals : body.locals = []
  localKinds : body.localKinds = []
  parameterHomes : body.parameterHomes = []
  opaqueVectorLocals : body.opaqueVectorLocals = []
  returnsValue : body.returnsValue = false
  returnNarrow : body.returnNarrow = none
  shapes : ∀ (index : Nat) (h : index < fields.length),
    body.fieldShape fields[index] = .value (8 * index) 8 false
  plainThis : body.argumentAccess 0 = .value none
  plainWords : ∀ (index : Nat), index < fields.length →
    body.argumentAccess (index + 1) = .value none

private theorem wordFieldsStoreCode_length (fields : List CIL.Extraction.FieldRef)
    (argIndex : Nat) :
    (wordFieldsStoreCode fields argIndex).length = 3 * fields.length := by
  induction fields generalizing argIndex with
  | nil => rfl
  | cons _ rest ih =>
    simp only [wordFieldsStoreCode, List.length_cons, ih]
    omega

private theorem run_wordFieldsStoreCode {program : CIL.Program} {callee : Nat}
    {body : CIL.Method} {this : Reference} {total activation : Nat} {allArgs : List Value}
    (found : program[callee]? = some body)
    (thisArg : allArgs[0]? = some (.reference (.address this)))
    (plainThis : body.argumentAccess 0 = .value none)
    (retAt : body.code[3 * total]? = some .ret)
    (returnsVoid : body.returnsValue = false)
    (returnNarrow : body.returnNarrow = none) :
    ∀ (fields : List CIL.Extraction.FieldRef) (words : List CIL.W64)
      (startIndex : Nat) (memory : Memory) (allocation : Allocation),
      fields ≠ [] →
      (sameLen : words.length = fields.length) →
      startIndex + fields.length = total →
      memory.WellFormed →
      AccessRequirements memory this (8 * total) 1 true allocation →
      (∀ (i : Nat) (hi : i < fields.length),
        body.code[3 * (startIndex + i)]? = some (.ldarg 0) ∧
        body.code[3 * (startIndex + i) + 1]? = some (.ldarg (startIndex + i + 1)) ∧
        body.code[3 * (startIndex + i) + 2]? = some (.stfld fields[i]) ∧
        body.fieldShape fields[i] = .value (8 * (startIndex + i)) 8 false ∧
        body.argumentAccess (startIndex + i + 1) = .value none ∧
        allArgs[startIndex + i + 1]? = some (.scalar (.i64 (words[i]'(sameLen.symm ▸ hi))))) →
      ∃ fuel final,
        run program fuel callee (3 * startIndex) allArgs ⟨activation, [], [], 0, []⟩ [] memory =
          .ok (final, []) ∧
        Confined [({ this with offset := this.offset + 8 * startIndex }, 8 * fields.length)]
          memory final ∧
        read final { this with offset := this.offset + 8 * startIndex } (8 * fields.length) 1 =
          .ok (sequentialWordBytes words) := by
  let frame : Frame := ⟨activation, [], [], 0, []⟩
  intro fields
  induction fields with
  | nil => intro _ _ _ _ nonempty; exact (nonempty rfl).elim
  | cons field rest ih =>
    intro words startIndex memory allocation _ sameLen fitsTotal formed ready site
    cases words with
    | nil => cases sameLen
    | cons word tailWords =>
      have tailLen : tailWords.length = rest.length := Nat.succ.inj sameLen
      obtain ⟨ld0, ldArg, stf, shape, plainWord, wordArg⟩ := site 0 (by simp)
      simp only [Nat.add_zero] at ld0 ldArg stf shape plainWord wordArg
      have slice8 := ready.slice formed (8 * startIndex) 8 (by decide) (by simp at fitsTotal; omega)
      have add8 := ready.add_slice formed 1 (8 * startIndex) 8 (by decide)
        (by simp at fitsTotal; omega)
      simp only [Nat.one_mul] at add8
      have len8 : (numberBytes word.toNat 8).length = 8 := numberBytes_length _ _
      obtain ⟨m1, written⟩ := write_succeeds (bytes := numberBytes word.toNat 8)
        (by simpa only [len8] using slice8.access)
      have formed1 := write_preserves_wellFormed _ _ _ _ _ formed written
      have ready1 := ready.after_write written
      have formedThis := access_reference_valid _ _ _ _ _ ready.access
      have step0 : step body (.ldarg 0) (3 * startIndex) allArgs frame [] memory =
          .ok (.next (3 * startIndex + 1) [.reference (.address this)] frame memory) := by
        rw [step_ldarg_value_eq body (3 * startIndex) allArgs frame memory 0 [] plainThis]
        simp only [thisArg, checkedValue, formValue, checkedAt, formedThis, Except.mapError,
          Bind.bind, Except.bind, Pure.pure, Except.pure]
      have step1 : step body (.ldarg (startIndex + 1)) (3 * startIndex + 1) allArgs frame
          [.reference (.address this)] memory =
          .ok (.next (3 * startIndex + 1 + 1)
            [.scalar (.i64 word), .reference (.address this)] frame memory) := by
        rw [step_ldarg_value_eq body (3 * startIndex + 1) allArgs frame memory
          (startIndex + 1) [.reference (.address this)] plainWord]
        simp only [wordArg, List.getElem_cons_zero, checkedValue, numericValue, ite_true,
          Bind.bind, Except.bind, Pure.pure, Except.pure]
      have step2 : step body (.stfld field) (3 * startIndex + 2) allArgs frame
          [.scalar (.i64 word), .reference (.address this)] memory =
          .ok (.next (3 * startIndex + 2 + 1) [] frame m1) := by
        rw [step_stfld_value_i64_eq body (3 * startIndex + 2) allArgs frame memory field
          (8 * startIndex) false shape word this []]
        simp only [checkedAt, add8, written, Except.mapError, Bind.bind, Except.bind,
          Pure.pure, Except.pure]
      have readHead1 : read m1 { this with offset := this.offset + 8 * startIndex } 8 1 =
          .ok (numberBytes word.toNat 8) := by
        simpa only [len8] using write_readback _ _ _ _ _ written
      have confined1 :
          Confined [({ this with offset := this.offset + 8 * startIndex },
            8 * (field :: rest).length)] memory m1 :=
        Confined.write_within written ⟨_, List.mem_singleton_self _, rfl, Nat.le_refl _,
          by simp only [len8, List.length_cons]; omega⟩
      cases rest with
      | nil =>
        cases tailWords with
        | cons _ _ => cases tailLen
        | nil =>
          have endPc : 3 * startIndex + 2 + 1 = 3 * total := by simp at fitsTotal; omega
          have stepRet : step body .ret (3 * total) allArgs frame [] m1 =
              .ok (.returned [] m1) := by
            simp only [step_ret_eq, returnNarrow, returnFrom_none_eq, unspecifiedOperands,
              List.take_nil, List.any_nil, Bool.false_eq_true, ite_false, returnsVoid,
              List.length_nil, ite_true, List.mapM_nil, Bind.bind, Except.bind, Pure.pure,
              Except.pure]
          have ran : ∃ fuel result returned,
              run program fuel callee (3 * startIndex) allArgs frame [] memory =
                .ok (result, returned) ∧
              (result = m1 ∧ returned = []) := by
            refine run_next_exists _ found ld0 step0 ?_
            refine run_next_exists _ found ldArg step1 ?_
            refine run_next_exists _ found stf step2 ?_
            rw [endPc]
            exact run_return_exists (post := fun r v => r = m1 ∧ v = []) found retAt stepRet
              rfl ⟨rfl, rfl⟩
          obtain ⟨fuel, res, vals, ranOk, eqRes, eqVals⟩ := ran
          rw [eqRes, eqVals] at ranOk
          refine ⟨fuel, m1, ranOk, confined1, ?_⟩
          simpa [sequentialWordBytes] using readHead1
      | cons nextField moreFields =>
        have nextStep := ih tailWords (startIndex + 1) m1 allocation (by simp) tailLen
          (by simp at fitsTotal ⊢; omega) formed1 ready1 (fun i hi => by
            obtain ⟨c0, c1, c2, sh, pw, wa⟩ := site (i + 1) (by simp at hi ⊢; omega)
            have idx : startIndex + (i + 1) = startIndex + 1 + i := by omega
            simp only [idx] at c0 c1 c2 sh pw wa
            exact ⟨c0, c1, c2, sh, pw, wa⟩)
        obtain ⟨tailFuel, final, tailRan, tailConfined, tailRead⟩ := nextStep
        have ran : ∃ fuel result returned,
            run program fuel callee (3 * startIndex) allArgs frame [] memory =
              .ok (result, returned) ∧
            (result = final ∧ returned = []) := by
          refine run_next_exists _ found ld0 step0 ?_
          refine run_next_exists _ found ldArg step1 ?_
          refine run_next_exists _ found stf step2 ?_
          have nextPc : 3 * startIndex + 2 + 1 = 3 * (startIndex + 1) := by omega
          rw [nextPc]
          exact ⟨tailFuel, final, [], tailRan, rfl, rfl⟩
        obtain ⟨fuel, res, vals, ranOk, eqRes, eqVals⟩ := ran
        rw [eqRes, eqVals] at ranOk
        have tailWidened :
            Confined [({ this with offset := this.offset + 8 * startIndex },
              8 * (field :: nextField :: moreFields).length)] m1 final :=
          tailConfined.widen_within fun entry member => by
            have same := List.mem_singleton.mp member
            subst same
            exact ⟨_, List.mem_singleton_self _, rfl, by simp; omega, by simp; omega⟩
        have headFinal : read final { this with offset := this.offset + 8 * startIndex } 8 1 =
            .ok (numberBytes word.toNat 8) :=
          tailConfined.read_apart formed1 readHead1 fun entry member => by
            have same := List.mem_singleton.mp member
            subst same
            exact Or.inr (Or.inl (by simp; omega))
        have widthEq : 8 + 8 * (nextField :: moreFields).length =
            8 * (field :: nextField :: moreFields).length := by
          simp only [List.length_cons]; omega
        have slice1 := ready1.slice formed1 (8 * startIndex)
          (8 * (field :: nextField :: moreFields).length) (by simp)
          (by simp at fitsTotal ⊢; omega)
        have combinedAccess :
            access final { this with offset := this.offset + 8 * startIndex }
              (8 + 8 * (nextField :: moreFields).length) 1 true = .ok () := by
          rw [widthEq]
          exact (tailConfined.access_write _ (formed1.access_bound slice1.access) _ 1).trans
            slice1.access
        have combinedRead := read_append (left := 8)
          (right := 8 * (nextField :: moreFields).length) combinedAccess headFinal
          (by simpa [Nat.add_assoc, show 8 * startIndex + 8 = 8 * (startIndex + 1) by omega]
            using tailRead)
        rw [widthEq] at combinedRead
        exact ⟨fuel, final, ranOk, confined1.trans tailWidened, combinedRead⟩

private theorem wordFieldsStoreCode_getElem? (fields : List CIL.Extraction.FieldRef)
    (argStart i : Nat) (hi : i < fields.length) :
    (wordFieldsStoreCode fields argStart)[3 * i]? = some (.ldarg 0) ∧
    (wordFieldsStoreCode fields argStart)[3 * i + 1]? = some (.ldarg (argStart + i)) ∧
    (wordFieldsStoreCode fields argStart)[3 * i + 2]? = some (.stfld fields[i]) := by
  induction fields generalizing argStart i with
  | nil => cases hi
  | cons field rest ih =>
    cases i with
    | zero => simp [wordFieldsStoreCode]
    | succ k =>
      have hk : k < rest.length := Nat.lt_of_succ_lt_succ hi
      obtain ⟨h0, h1, h2⟩ := ih (argStart + 1) k hk
      have a0 : 3 * (k + 1) = 3 * k + 3 := by omega
      have argEq : argStart + 1 + k = argStart + (k + 1) := by omega
      simp only [wordFieldsStoreCode, a0, List.getElem?_cons_succ, List.getElem_cons_succ, ← argEq]
      exact ⟨h0, h1, h2⟩

/-- Any constructor matching `SequentialWordFields body fields` satisfies
    `wordFieldsContract fields.length`. -/
theorem wordFieldsContract_holds {program : CIL.Program} {callee : Nat} {body : CIL.Method}
    {fields : List CIL.Extraction.FieldRef}
    (found : program[callee]? = some body)
    (witness : SequentialWordFields body fields) :
    (wordFieldsContract fields.length).Holds program callee := by
  rintro ⟨this, words⟩ memory ⟨sameLen, formed, writable⟩
  dsimp only [wordFieldsContract] at sameLen writable
  obtain ⟨allocation, ready⟩ := access_requirements writable
  have formedThis := access_reference_valid _ _ _ _ _ writable
  have checkedArgs :
      ((wordFieldsContract fields.length).args (this, words)).mapM (checkedValue memory) =
        .ok ((wordFieldsContract fields.length).args (this, words)) := by
    simp only [wordFieldsContract, List.mapM_cons, checkedValue, formValue, checkedAt, formedThis,
      Except.mapError, Bind.bind, Except.bind, Pure.pure, Except.pure]
    have scalarChecked : ∀ (ws : List CIL.W64),
        (ws.map fun w => Value.scalar (.i64 w)).mapM (checkedValue memory) =
          .ok (ws.map fun w => Value.scalar (.i64 w)) := by
      intro ws
      induction ws with
      | nil => rfl
      | cons w rest ih =>
        simp [checkedValue, numericValue, ih, Bind.bind, Except.bind, Pure.pure, Except.pure]
    rw [scalarChecked]
  have setup : enterFrame body ((wordFieldsContract fields.length).args (this, words)) memory =
      .ok (⟨memory.nextIdentity, [], [], 0, []⟩, memory.enterActivation) := by
    simp only [enterFrame, witness.opaqueVectorLocals, makeSelectedLocals, List.isEmpty_nil,
      ite_true, witness.localKinds, witness.locals, makeLocals, witness.parameterHomes,
      makeParameterHomes, List.map_nil, Bind.bind, Except.bind, Pure.pure, Except.pure,
      List.append_nil]
  have retAt : body.code[3 * fields.length]? = some .ret := by
    rw [witness.code, wordFieldsConstructorCode,
      List.getElem?_append_right (by rw [wordFieldsStoreCode_length]; exact Nat.le_refl _),
      wordFieldsStoreCode_length, Nat.sub_self]
    rfl
  have enteredReady : AccessRequirements memory.enterActivation this (8 * fields.length)
      1 true allocation := { ready with }
  obtain ⟨fuel, final, ran, confined, readback⟩ :=
    run_wordFieldsStoreCode found rfl witness.plainThis retAt witness.returnsValue
      witness.returnNarrow fields words 0 memory.enterActivation allocation witness.nonempty sameLen
      (Nat.zero_add _) (memory.enterActivation_setup.wellFormed formed) enteredReady (fun i hi => by
        obtain ⟨c0, c1, c2⟩ := wordFieldsStoreCode_getElem? fields 1 i hi
        have lenStore := wordFieldsStoreCode_length fields 1
        have b0 : body.code[3 * (0 + i)]? = some (.ldarg 0) := by
          rw [witness.code, wordFieldsConstructorCode,
            List.getElem?_append_left (by rw [lenStore]; omega)]
          simpa using c0
        have b1 : body.code[3 * (0 + i) + 1]? = some (.ldarg (0 + i + 1)) := by
          rw [witness.code, wordFieldsConstructorCode,
            List.getElem?_append_left (by rw [lenStore]; omega)]
          simpa [Nat.add_comm 1 i] using c1
        have b2 : body.code[3 * (0 + i) + 2]? = some (.stfld fields[i]) := by
          rw [witness.code, wordFieldsConstructorCode,
            List.getElem?_append_left (by rw [lenStore]; omega)]
          simpa using c2
        have argAt : ((wordFieldsContract fields.length).args (this, words))[0 + i + 1]? =
            some (.scalar (.i64 (words[i]'(sameLen.symm ▸ hi)))) := by
          simp [wordFieldsContract, List.getElem?_eq_getElem (sameLen.symm ▸ hi)]
        exact ⟨b0, b1, b2, by simpa using witness.shapes i hi,
          by simpa using witness.plainWords i hi, argAt⟩)
  have sameThis : ({ this with offset := this.offset + 8 * 0 } : Reference) = this := by
    cases this; simp
  rw [sameThis] at confined readback
  apply WP.adequate.mpr
  refine invoke_exists_of_run found checkedArgs setup ?_
  refine ⟨fuel, final, [], by simpa using ran, ?_, (), rfl, ?_⟩
  · simpa [wordFieldsContract, leaveFrame] using (Confined.enterActivation _ memory).trans confined
  · simpa [wordFieldsContract, leaveFrame] using readback

#print axioms sequentialWordBytes_length
#print axioms wordFieldsContract_constructs
#print axioms wordFieldsContract_holds

open Lean Elab Tactic Meta in
/-- Normalize `List.drop (List.length constructor.parameters) stack` in the continuation goal
    produced by `cil_contract_construct` without unfolding the constructed value. -/
elab "cil_normalize_construct_stack" : tactic => do
  let goal ← getMainGoal
  goal.withContext do
    let target ← instantiateMVars (← goal.getType)
    let normalized ← Meta.transform target (pre := fun e => do
      if let some #[_, nExpr, listExpr] := argumentsOf? e ``List.drop 3 then
        if let some count ← getNatValue? (← Meta.reduce nExpr) then
          let mut cursor := listExpr
          let mut ok := true
          for _ in [:count] do
            if let some #[_, _, tail] := argumentsOf? cursor ``List.cons 3 then
              cursor := tail
            else
              ok := false
              break
          if ok then return .done cursor
      return .continue)
    unless normalized == target do
      replaceMainGoal [← goal.replaceTargetDefEq normalized]

open Lean Elab Tactic Meta in
/-- Discharges construct `wellFormed` and `precondition` side goals (including tags renamed by
    `cil_name_obligations` to `wellFormed.<callee>` / `precondition.<callee>`) when derivable from
    context and the constructor's `ConstructStorage`, leaving any unproved goal untouched. -/
elab "cil_construct_obligations_side" "[" facts:term,* "]" : tactic => do
  let goals ← getGoals
  let mut remaining : List MVarId := []
  for goal in goals do
    let tag ← goal.getTag
    if tag == `wellFormed || tag.getRoot == `wellFormed then
      let rem ← Tactic.run goal (evalTactic (← `(tactic| try cil_well_formed_side)))
      remaining := remaining ++ rem
    else if tag == `issued || tag.getRoot == `issued then
      let rem ← Tactic.run goal (evalTactic
        (← `(tactic| try first | cil_activation_issued | cil_activation_issued_side)))
      remaining := remaining ++ rem
    else if tag == `precondition || tag.getRoot == `precondition then
      let rem ← Tactic.run goal do
        let savedPre ← saveState
        try
          let (fvars, preGoal) ← (← getMainGoal).introNP 3
          let tempExpr := mkFVar fvars[1]!
          let storageExpr := mkFVar fvars[2]!
          let storageSize? : Option Expr ← preGoal.withContext do
            let sTy := (← instantiateMVars (← inferType storageExpr)).consumeMData
            match argumentsOf? sTy `CIL.Safety.ConstructStorage 4 with
            | some #[_, _, _, sWidth] => pure (some sWidth)
            | _ => pure none
          let mut work := [preGoal]
          let mut allClosed := true
          while !work.isEmpty do
            let cur :: rest := work | break
            work := rest
            let (cur, curTarget) ← cur.withContext do
              let raw := (← instantiateMVars (← cur.getType)).consumeMData
              if raw.isAppOfArity ``And 2 || raw.eq?.isSome ||
                  raw.isAppOf ``Memory.WellFormed ||
                  raw.isAppOf `CIL.Safety.ValidCall ||
                  raw.isAppOf `CIL.Safety.StaticWorldValid ||
                  raw.isConstOf ``True then
                pure (cur, raw)
              else
                let reduced := (← reduceContractPreType raw).consumeMData
                let reduced ← if reduced == raw then pure (← whnf raw).consumeMData
                  else pure reduced
                pure (← cur.replaceTargetDefEq reduced, reduced)
            if curTarget.isAppOfArity ``And 2 then
              work := (← cur.apply (mkConst ``And.intro)) ++ work
            else if curTarget.isConstOf ``True then
              cur.assign (mkConst ``True.intro)
            else
              let closed : Bool ← cur.withContext do
                let tryAssign (proof : Expr) : MetaM Bool := do
                  if ← withNewMCtxDepth (isDefEq (← inferType proof) curTarget) then
                    cur.assign proof
                    return true
                  return false
                if curTarget.isAppOfArity ``Memory.WellFormed 1 then
                  if ← tryAssign (← mkAppM `CIL.Safety.ConstructStorage.formed #[storageExpr]) then
                    return true
                  return (← Tactic.run cur (evalTactic (← `(tactic| cil_well_formed_side)))).isEmpty
                else if let some (_, lhs, rhs) := curTarget.eq? then
                  let lhsC := lhs.consumeMData
                  if let some #[_, aRef, aWidth, _, _] :=
                      argumentsOf? lhsC ``CIL.Safety.access 5 then
                    -- Compare widths first so `isDefEq` never unfolds `CIL.Safety.access`.
                    let sameWidth ← match storageSize? with
                      | some sWidth => withNewMCtxDepth (isDefEq aWidth sWidth)
                      | none => pure true
                    if sameWidth then
                      if ← tryAssign
                          (← mkAppM `CIL.Safety.ConstructStorage.writable #[storageExpr]) then
                        return true
                    if ← cur.assumptionCore then return true
                    if aRef.consumeMData == tempExpr ||
                        (← whnf aRef).consumeMData == tempExpr then
                      return false
                    return (← dischargePreconditionGoal cur none facts.getElems).isEmpty
                  else if let some #[_, rRef, rWidth, _] :=
                      argumentsOf? lhsC ``CIL.Safety.read 4 then
                    let sameWidth ← match storageSize? with
                      | some sWidth => withNewMCtxDepth (isDefEq rWidth sWidth)
                      | none => pure true
                    if sameWidth then
                      let zeroed ← mkAppM `CIL.Safety.ConstructStorage.zeroed #[storageExpr]
                      if ← tryAssign zeroed then return true
                      if rRef.consumeMData == tempExpr ||
                          (← whnf rRef).consumeMData == tempExpr then
                        let zTerm ← Term.exprToSyntax zeroed
                        if (← Tactic.run cur
                            (evalTactic (← `(tactic| simpa using $zTerm)))).isEmpty then
                          return true
                        return false
                    if ← cur.assumptionCore then return true
                    if rRef.consumeMData == tempExpr ||
                        (← whnf rRef).consumeMData == tempExpr then
                      return false
                    return (← dischargePreconditionGoal cur none facts.getElems).isEmpty
                  else if lhsC.isAppOfArity ``CIL.Safety.form 2 ||
                      lhsC.isAppOfArity `CIL.Safety.SpanView.validate 2 then
                    if ← cur.assumptionCore then return true
                    return (← dischargePreconditionGoal cur none facts.getElems).isEmpty
                  else
                    if ← withNewMCtxDepth (isDefEq lhs rhs) then
                      cur.assign (← mkEqRefl lhs)
                      return true
                    if ← cur.assumptionCore then return true
                    return (← Tactic.run cur
                      (evalTactic (← `(tactic| first | decide | trivial)))).isEmpty
                else if let some #[_, ins, outs] :=
                    argumentsOf? curTarget `CIL.Safety.ValidCall 3 then
                  if ← withTransparency .reducible (tryAssign
                      (← mkAppM `CIL.Safety.ConstructStorage.validCall #[storageExpr])) then
                    return true
                  if ← cur.assumptionCore then return true
                  -- Skip caller search when the sole output is `temp` with a mismatched width.
                  if ins.consumeMData.isAppOf ``List.nil then
                    if let some #[_, hd, tl] := argumentsOf? outs.consumeMData ``List.cons 3 then
                      if tl.consumeMData.isAppOf ``List.nil then
                        if let some #[outRef, _] :=
                            argumentsOf? (← whnf hd).consumeMData `CIL.Safety.ArgumentView.mk 2 then
                          if outRef.consumeMData == tempExpr ||
                              (← whnf outRef).consumeMData == tempExpr then
                            return false
                  return (← dischargePreconditionGoal cur none facts.getElems).isEmpty
                else if curTarget.isAppOf `CIL.Safety.StaticWorldValid ||
                    curTarget.isAppOf `CIL.Safety.Apart then
                  if ← cur.assumptionCore then return true
                  return (← dischargePreconditionGoal cur none facts.getElems).isEmpty
                else
                  if ← cur.assumptionCore then return true
                  return (← Tactic.run cur
                    (evalTactic (← `(tactic| first | decide | trivial)))).isEmpty
              if !closed then
                allClosed := false
                break
          if allClosed then setGoals [] else savedPre.restore
        catch _ => savedPre.restore
      remaining := remaining ++ rem
    else
      remaining := remaining ++ [goal]
  setGoals remaining

/-- Apply a constructor contract at the fetched `newobj`, discharging `wellFormed` and standard
    storage `precondition` goals when derivable from context and leaving any remaining
    `wellFormed`, `issued`, `precondition`, and continuation (with `stack.drop` normalized). -/
syntax "cil_contract_construct" term:max term:max term:max "[" term,* "]" : tactic

macro_rules
  | `(tactic| cil_contract_construct $holds $constructs $input [$facts:term,*]) =>
  `(tactic| (
    try apply CIL.Safety.WP.adequate.mpr
    refine CIL.Safety.run_newobj_aggregate_of_contract $holds $constructs $input
      (by cil_lookup [$[$facts:term],*])
      (by cil_lookup [$[$facts:term],*])
      (by first | rfl | simp only [cil_code, cil_step, $[$facts:term],*])
      (by decide) ?wellFormed ?issued (by simp)
      (by first | rfl | (simp [CIL.Safety.checkedValue, CIL.Safety.numericValue,
          $[$facts:term],*] <;>
        (repeat constructor) <;> rfl))
      (by intro _; rfl) (by intro _; rfl) ?precondition ?_
      (by simp [CIL.Safety.Value.hasUnspecified, CIL.Value.hasUnspecified, $[$facts:term],*])
    all_goals try cil_normalize_construct_stack
    cil_name_obligations $holds
    cil_construct_obligations_side [$[$facts:term],*]))

end CIL.Safety
