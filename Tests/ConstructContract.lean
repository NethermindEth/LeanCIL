import CIL.MethodIdentity
import CIL.StructuralLabels
import CIL.Safety.ConstructContract
import CIL.Safety.CallingFields
import CIL.Safety.WordMemory
import CIL.Safety.ReturnMemory

/-! The C# fixture's bodies: `Root(x, y) => new Pair(x, y).High + new Word(y, 1, 2, x).U3`. -/
namespace Tests.ConstructContract.Extracted

open CIL

@[cil_code] def fieldEnvironment : LayoutEnvironment :=
  { rawLayouts := [
      { identity := "Constructs.Pair", explicit := false, packing := 0, declaredSize := 0,
        fields := List.replicate 2 { type := .unsigned64 } },
      { identity := "Constructs.Word", explicit := false, packing := 0, declaredSize := 0,
        fields := List.replicate 4 { type := .unsigned64 } },
      { identity := "Constructs.Logged", explicit := false, packing := 0, declaredSize := 0,
        fields := [{ type := .unsigned64 }] }]
    layouts := #[⟨⟨16, [⟨0, 8, false⟩, ⟨8, 8, false⟩]⟩, 8, []⟩,
      ⟨⟨32, [⟨0, 8, false⟩, ⟨8, 8, false⟩, ⟨16, 8, false⟩, ⟨24, 8, false⟩]⟩, 8, []⟩,
      ⟨⟨8, [⟨0, 8, false⟩]⟩, 8, []⟩] }

theorem layouts_valid : Extraction.LayoutsValid fieldEnvironment.rawLayouts fieldEnvironment.layouts .x64 :=
  by decide +kernel
#print axioms layouts_valid

def pairLow : Extraction.FieldRef :=
  { owner := .aggregate "Constructs.Pair" 0, index := 0, name := name!"Low",
    type := .primitive .uint64 }
cil_field_shape fieldEnvironment pairLow

def pairHigh : Extraction.FieldRef :=
  { owner := .aggregate "Constructs.Pair" 0, index := 1, name := name!"High",
    type := .primitive .uint64 }
cil_field_shape fieldEnvironment pairHigh

def limb0 : Extraction.FieldRef :=
  { owner := .aggregate "Constructs.Word" 1, index := 0, name := name!"U0",
    type := .primitive .uint64 }
cil_field_shape fieldEnvironment limb0

def limb1 : Extraction.FieldRef :=
  { owner := .aggregate "Constructs.Word" 1, index := 1, name := name!"U1",
    type := .primitive .uint64 }
cil_field_shape fieldEnvironment limb1

def limb2 : Extraction.FieldRef :=
  { owner := .aggregate "Constructs.Word" 1, index := 2, name := name!"U2",
    type := .primitive .uint64 }
cil_field_shape fieldEnvironment limb2

def limb3 : Extraction.FieldRef :=
  { owner := .aggregate "Constructs.Word" 1, index := 3, name := name!"U3",
    type := .primitive .uint64 }
cil_field_shape fieldEnvironment limb3

def loggedValue : Extraction.FieldRef :=
  { owner := .aggregate "Constructs.Logged" 2, index := 0, name := name!"Value",
    type := .primitive .uint64 }
cil_field_shape fieldEnvironment loggedValue

def method0Signature : String := "System.UInt64 Constructs.Calls::Root(System.UInt64,System.UInt64)"
def method1Signature : String := "System.Void Constructs.Word::.ctor(System.UInt64,System.UInt64,System.UInt64,System.UInt64)"
def method2Signature : String := "System.Void Constructs.Pair::.ctor(System.UInt64,System.UInt64)"
@[cil_code] def method0 : Method := {
  environment := fieldEnvironment, returnsValue := true, locals := [],
  code := [.ldarg 0, .ldarg 1, .newobj (.arity 2), .ldfld Extracted.pairHigh, .ldarg 1, .ldc_i4 1, .conv_i8,
    .ldc_i4 2, .conv_i8, .ldarg 0, .newobj (.arity 4), .ldfld limb3, .add, .ret],
  links := [(2, .aggregate 2 16), (10, .aggregate 1 32)] }
@[cil_code] def method1 : Method := { environment := Extracted.fieldEnvironment, returnsValue := false, locals := [], code :=
  [.ldarg 0, .ldarg 1, .stfld limb0, .ldarg 0, .ldarg 2, .stfld limb1, .ldarg 0, .ldarg 3,
    .stfld limb2, .ldarg 0, .ldarg 4, .stfld limb3, .ret] }
@[cil_code] def method2 : Method := { environment := Extracted.fieldEnvironment, returnsValue := false, locals := [], code :=
  [.ldarg 0, .ldarg 1, .stfld Extracted.pairLow, .ldarg 0, .ldarg 2, .stfld pairHigh, .ret] }
@[cil_code] def program : Program := [method0, method1, method2]
def signatures : List String := [method0Signature, method1Signature, method2Signature]

end Tests.ConstructContract.Extracted

namespace Tests.ConstructContract

open CIL.Safety

bind_method root rootBody := "System.UInt64 Constructs.Calls::Root(System.UInt64,System.UInt64)"
bind_method pair pairBody := "System.Void Constructs.Pair::.ctor(System.UInt64,System.UInt64)"
bind_method word wordBody := "System.Void Constructs.Word::.ctor(System.UInt64,System.UInt64,System.UInt64,System.UInt64)"

structure PairInput where
  this : Reference
  low : CIL.W64
  high : CIL.W64

def pairBytes (input : PairInput) : List (BitVec 8) :=
  numberBytes input.low.toNat 8 ++ numberBytes input.high.toNat 8

/-- `newobj` supplies formed, writable storage; the constructor fixes every byte of it. -/
def pairContract : MethodContract PairInput Unit where
  args input := [.reference (.address input.this), .scalar (.i64 input.low), .scalar (.i64 input.high)]
  results _ := []
  pre input m := m.WellFormed ∧ access m input.this 16 1 true = .ok ()
  footprint input := [(input.this, 16)]
  post input _ final _ := read final input.this 16 1 = .ok (pairBytes input)

theorem pair_constructs : pairContract.Constructs 16 PairInput.this fun input _ => pairBytes input :=
  ⟨fun _ => rfl, fun _ _ _ _ readback => readback⟩

structure WordInput where
  this : Reference
  u0 : CIL.W64
  u1 : CIL.W64
  u2 : CIL.W64
  u3 : CIL.W64

def wordBytes (input : WordInput) : List (BitVec 8) :=
  numberBytes input.u0.toNat 8 ++ numberBytes input.u1.toNat 8 ++ numberBytes input.u2.toNat 8 ++
    numberBytes input.u3.toNat 8

/-- The 32-byte layout of a four-limb 256-bit integer. -/
def wordContract : MethodContract WordInput Unit where
  args input := [.reference (.address input.this), .scalar (.i64 input.u0), .scalar (.i64 input.u1),
    .scalar (.i64 input.u2), .scalar (.i64 input.u3)]
  results _ := []
  pre input m := m.WellFormed ∧ access m input.this 32 1 true = .ok ()
  footprint input := [(input.this, 32)]
  post input _ final _ := read final input.this 32 1 = .ok (wordBytes input)

theorem word_constructs : wordContract.Constructs 32 WordInput.this fun input _ => wordBytes input :=
  ⟨fun _ => rfl, fun _ _ _ _ readback => readback⟩

def rootContract : MethodContract (CIL.W64 × CIL.W64) CIL.W64 where
  args input := [.scalar (.i64 input.1), .scalar (.i64 input.2)]
  results v := [.scalar (.i64 v)]
  pre _ m := m.WellFormed
  footprint _ := []
  post input _ _ v := v = input.2 + input.1

theorem pair_holds : pairContract.Holds Extracted.program pair := by
  rintro ⟨⟨id, offset⟩, low, high⟩ m ⟨formed, writable⟩
  dsimp only [pairContract] at low high m formed writable
  have enteredFormed := m.enterActivation_setup.wellFormed formed
  have enteredWritable := (access_enterActivation m _ _ _ _).trans writable
  obtain ⟨allocation, ready⟩ := access_requirements enteredWritable
  have length : ∀ v : CIL.W64, (numberBytes v.toNat 8).length = 8 := by simp [numberBytes]
  have first := ready.slice enteredFormed 0 8 (by decide) (by decide)
  obtain ⟨m1, w1⟩ := write_succeeds (bytes := numberBytes low.toNat 8) (by simpa only [length] using first.access)
  have formed1 := write_preserves_wellFormed _ _ _ _ _ enteredFormed w1
  have ready1 := ready.after_write w1
  have second := ready1.slice formed1 8 8 (by decide) (by decide)
  obtain ⟨m2, w2⟩ := write_succeeds (bytes := numberBytes high.toNat 8) (by simpa only [length] using second.access)
  have a1 := ready.add_slice enteredFormed 1 0 8 (by decide) (by decide)
  have a2 := ready1.add_slice formed1 1 8 8 (by decide) (by decide)
  have f0 := access_reference_valid _ _ _ _ _ writable
  have f1 := access_reference_valid _ _ _ _ _ ready1.access
  simp only [Nat.add_zero, Nat.one_mul] at a1 a2 w1
  have low1 := write_readback _ _ _ _ _ w1
  have low2 := write_preserves_disjoint_read w2 low1 (Or.inr (Or.inl (by simp [length])))
  have high2 := write_readback _ _ _ _ _ w2
  rw [length] at low2 high2
  have readback := read_append (left := 8) (right := 8) ((ready1.after_write w2).access) low2 high2
  have c1 : Confined [(⟨id, offset⟩, 16)] m.enterActivation m1 :=
    Confined.write_within w1 ⟨_, List.mem_singleton_self _, rfl, by simp, by simp [length]⟩
  have c2 : Confined [(⟨id, offset⟩, 16)] m1 m2 :=
    Confined.write_within w2 ⟨_, List.mem_singleton_self _, rfl, by simp, by simp [length]⟩
  refine MethodContract.Holds.intro m2 () ?_ ((Confined.enterActivation _ m).trans (c1.trans c2))
    readback
  cil_checked_steps [f0, f1, a1, a2, w1, w2]

theorem word_holds : wordContract.Holds Extracted.program word := by
  rintro ⟨⟨id, offset⟩, u0, u1, u2, u3⟩ m ⟨formed, writable⟩
  dsimp only [wordContract] at *
  have enteredFormed := m.enterActivation_setup.wellFormed formed
  have enteredWritable := (access_enterActivation m _ _ _ _).trans writable
  obtain ⟨allocation, ready⟩ := access_requirements enteredWritable
  have length : ∀ v : CIL.W64, (numberBytes v.toNat 8).length = 8 := by simp [numberBytes]
  obtain ⟨m1, w1⟩ := write_succeeds (bytes := numberBytes u0.toNat 8)
    (by simpa only [length] using (ready.slice enteredFormed 0 8 (by decide) (by decide)).access)
  have formed1 := write_preserves_wellFormed _ _ _ _ _ enteredFormed w1
  have ready1 := ready.after_write w1
  obtain ⟨m2, w2⟩ := write_succeeds (bytes := numberBytes u1.toNat 8)
    (by simpa only [length] using (ready1.slice formed1 8 8 (by decide) (by decide)).access)
  have formed2 := write_preserves_wellFormed _ _ _ _ _ formed1 w2
  have ready2 := ready1.after_write w2
  obtain ⟨m3, w3⟩ := write_succeeds (bytes := numberBytes u2.toNat 8)
    (by simpa only [length] using (ready2.slice formed2 16 8 (by decide) (by decide)).access)
  have formed3 := write_preserves_wellFormed _ _ _ _ _ formed2 w3
  have ready3 := ready2.after_write w3
  obtain ⟨m4, w4⟩ := write_succeeds (bytes := numberBytes u3.toNat 8)
    (by simpa only [length] using (ready3.slice formed3 24 8 (by decide) (by decide)).access)
  have formed4 := write_preserves_wellFormed _ _ _ _ _ formed3 w4
  have ready4 := ready3.after_write w4
  have a1 := ready.add_slice enteredFormed 1 0 8 (by decide) (by decide)
  have a2 := ready1.add_slice formed1 1 8 8 (by decide) (by decide)
  have a3 := ready2.add_slice formed2 1 16 8 (by decide) (by decide)
  have a4 := ready3.add_slice formed3 1 24 8 (by decide) (by decide)
  have f0 := access_reference_valid _ _ _ _ _ writable
  have f1 := access_reference_valid _ _ _ _ _ ready1.access
  have f2 := access_reference_valid _ _ _ _ _ ready2.access
  have f3 := access_reference_valid _ _ _ _ _ ready3.access
  simp only [Nat.add_zero, Nat.one_mul] at a1 a2 a3 a4 w1
  have r1 := write_readback _ _ _ _ _ w1
  have r2 := write_readback _ _ _ _ _ w2
  have r3 := write_readback _ _ _ _ _ w3
  have r4 := write_readback _ _ _ _ _ w4
  rw [length] at r1 r2 r3 r4
  -- Each limb survives the later, disjoint limb writes.
  have later : ∀ {a b : Memory} {r : Reference} {bytes old : List (BitVec 8)} {start : Nat},
      write a { allocation := id, offset := offset + start } bytes 1 = .ok b →
      read a r 8 1 = .ok old → r.offset + 8 ≤ offset + start → read b r 8 1 = .ok old :=
    fun written readable before => write_preserves_disjoint_read written readable (Or.inr (Or.inl before))
  have two := read_append (left := 8) (right := 8) (ready4.slice formed4 0 16 (by decide) (by decide)).access
    (later w4 (later w3 (later w2 r1 (by simp)) (by simp)) (by simp)) (later w4 (later w3 r2 (by simp)) (by simp))
  have three := read_append (left := 16) (right := 8) (ready4.slice formed4 0 24 (by decide) (by decide)).access
    (by simpa using two) (later w4 r3 (by simp))
  have readback := read_append (left := 24) (right := 8) ready4.access (by simpa using three) r4
  have covered : ∀ {a b : Memory} {start : Nat} {bytes : List (BitVec 8)},
      write a { allocation := id, offset := offset + start } bytes 1 = .ok b → start + bytes.length ≤ 32 →
      Confined [(⟨id, offset⟩, 32)] a b :=
    fun written inside => Confined.write_within written ⟨_, List.mem_singleton_self _, rfl, by simp, by simp; omega⟩
  cil_contract_steps [f0, f1, f2, f3, a1, a2, a3, a4, w1, w2, w3, w4]
  refine ⟨(Confined.enterActivation _ m).trans ((covered (start := 0) w1 (by simp [length])).trans
    ((covered w2 (by simp [length])).trans
    ((covered w3 (by simp [length])).trans (covered w4 (by simp [length]))))), (), rfl, ?_⟩
  simpa [wordBytes, List.append_assoc] using readback

/-- Uses only the constructors' contracts at their `newobj` sites; neither constructor body is unfolded. -/
theorem root_holds (pairHolds : pairContract.Holds Extracted.program pair)
    (wordHolds : wordContract.Holds Extracted.program word) : rootContract.Holds Extracted.program root := by
  rintro ⟨x, y⟩ m formed
  dsimp only [rootContract, MethodContract.Returns] at *
  cil_contract_steps []
  cil_contract_construct pairHolds pair_constructs (fun this => ⟨this, x, y⟩) []
  intro t1 m1 final1 _ storage1 built1 kept1
  have framed1 := built1.framed
  have length : ∀ n, (numberBytes n 8).length = 8 := by simp [numberBytes]
  have size1 : (pairBytes ⟨t1, x, y⟩).length = 16 := by simp [pairBytes, length]
  have high1 : ((pairBytes ⟨t1, x, y⟩).drop 8).take 8 = numberBytes y.toNat 8 := by
    simp [pairBytes, length, List.take_of_length_le]
  cil_contract_steps [size1, high1, decode_word64]
  cil_contract_construct wordHolds word_constructs (fun this => ⟨this, y, 1#64, 2#64, x⟩) []
  intro t2 m2 final2 _ storage2 built2 _
  have framed2 := built2.framed
  have size2 : (wordBytes ⟨t2, y, 1#64, 2#64, x⟩).length = 32 := by simp [wordBytes, length]
  have top2 : ((wordBytes ⟨t2, y, 1#64, 2#64, x⟩).drop 24).take 8 = numberBytes x.toNat 8 := by
    simp only [wordBytes, List.append_assoc]
    rw [List.drop_append, List.drop_eq_nil_of_le (by simp [length]), length, List.drop_append,
      List.drop_eq_nil_of_le (by simp [length]), length, List.drop_left' (length _)]
    simp [length, List.take_of_length_le]
  cil_contract_steps [size2, top2, decode_word64]
  -- Both temporaries are fresh in the caller's frame, which expires them on return.
  have kept1 : Confined [] m final1 :=
    (Confined.enterActivation _ m).trans <|
      (storage1.confined framed1).forget_fresh (fresh := [(t1, 16)]) (by simp [storage1.fresh])
  have kept2 : Confined [] final1 final2 :=
    (storage2.confined framed2).forget_fresh (fresh := [(t2, 32)]) (by simp [storage2.fresh])
  have owned : ∀ id ∈ [t2.allocation, t1.allocation], m.nextIdentity ≤ id := by
    simp [storage1.fresh, storage2.fresh, kept1.grows, Memory.enterActivation]
  exact ⟨(kept1.trans kept2).after_leaveFrame owned, _, rfl, rfl⟩

theorem root_correct : rootContract.Holds Extracted.program root := root_holds pair_holds word_holds

/-! `newobj` zeroes its storage first, so an unassigned `High` reads back as zero, not uninitialized. -/
namespace Defaults

@[cil_code] def caller : CIL.Method := { environment := Extracted.fieldEnvironment, returnsValue := true, locals := [], code :=
  [.ldarg 0, .newobj (.arity 1), .ldfld Extracted.pairHigh, .ret], links := [(1, .aggregate 1 16)] }
@[cil_code] def lowOnly : CIL.Method := { environment := Extracted.fieldEnvironment, returnsValue := false, locals := [], code :=
  [.ldarg 0, .ldarg 1, .stfld Extracted.pairLow, .ret] }
@[cil_code] def program : CIL.Program := [caller, lowOnly]

structure LowInput where
  this : Reference
  low : CIL.W64

def lowBytes (input : LowInput) : List (BitVec 8) := numberBytes input.low.toNat 8 ++ List.replicate 8 0

/-- The precondition includes the zeroed storage that `newobj` supplies. -/
def lowContract : MethodContract LowInput Unit where
  args input := [.reference (.address input.this), .scalar (.i64 input.low)]
  results _ := []
  pre input m := m.WellFormed ∧ access m input.this 16 1 true = .ok () ∧
    read m input.this 16 1 = .ok (List.replicate 16 0)
  footprint input := [(input.this, 16)]
  post input _ final _ := read final input.this 16 1 = .ok (lowBytes input)

theorem low_constructs : lowContract.Constructs 16 LowInput.this fun input _ => lowBytes input :=
  ⟨fun _ => rfl, fun _ _ _ _ readback => readback⟩

theorem low_holds : lowContract.Holds program 1 := by
  rintro ⟨⟨id, offset⟩, low⟩ m ⟨formed, writable, zeroed⟩
  dsimp only [lowContract] at *
  have enteredFormed := m.enterActivation_setup.wellFormed formed
  have enteredWritable := (access_enterActivation m _ _ _ _).trans writable
  obtain ⟨allocation, ready⟩ := access_requirements enteredWritable
  have length : ∀ n, (numberBytes n 8).length = 8 := by simp [numberBytes]
  obtain ⟨m1, w1⟩ := write_succeeds (bytes := numberBytes low.toNat 8)
    (by simpa only [length] using (ready.slice enteredFormed 0 8 (by decide) (by decide)).access)
  have a1 := ready.add_slice enteredFormed 1 0 8 (by decide) (by decide)
  have f0 := access_reference_valid _ _ _ _ _ writable
  simp only [Nat.add_zero, Nat.one_mul] at a1 w1
  have assigned := write_readback _ _ _ _ _ w1
  rw [length] at assigned
  have untouched := write_preserves_disjoint_read w1
    (read_slice_bytes enteredFormed ((read_enterActivation _ _ _ _).trans zeroed) 8 8
      (by decide) (by decide))
    (Or.inr (Or.inr (by simp [length])))
  have readback := read_append (left := 8) (right := 8) (ready.after_write w1).access assigned untouched
  cil_contract_steps [f0, a1, w1]
  exact ⟨(Confined.enterActivation _ m).trans (Confined.write_within w1
    ⟨_, List.mem_singleton_self _, rfl, by simp, by simp [length]⟩),
    (), rfl, by simpa [lowBytes] using readback⟩

def callerContract : MethodContract CIL.W64 CIL.W64 where
  args x := [.scalar (.i64 x)]
  results v := [.scalar (.i64 v)]
  pre _ m := m.WellFormed
  footprint _ := []
  post _ _ _ v := v = 0

theorem caller_holds (lowHolds : lowContract.Holds program 1) : callerContract.Holds program 0 := by
  intro x m formed
  dsimp only [callerContract, MethodContract.Returns] at *
  cil_contract_steps []
  cil_contract_construct lowHolds low_constructs (fun this => ⟨this, x⟩) []
  intro t m1 final _ storage built _
  have framed := built.framed
  have size : (lowBytes ⟨t, x⟩).length = 16 := by simp [lowBytes, numberBytes]
  have high : ((lowBytes ⟨t, x⟩).drop 8).take 8 = List.replicate 8 0 := by
    simp [lowBytes, numberBytes, List.take_of_length_le]
  have zero : BitVec.ofNat 64 (byteNumber (List.replicate 8 (0 : BitVec 8))) = 0 := by decide
  cil_contract_steps [size, high, zero]
  have kept : Confined [] m final :=
    (Confined.enterActivation _ m).trans <|
      (storage.confined framed).forget_fresh (fresh := [(t, 16)]) (by simp [storage.fresh])
  exact ⟨kept.after_leaveFrame (by simp [storage.fresh, Memory.enterActivation]), _, rfl, rfl⟩

theorem caller_correct : callerContract.Holds program 0 := caller_holds low_holds

end Defaults

/-! Contracts without write authority, with writes outside the footprint, or with a narrower readback fail. -/
namespace Rejected

/-- Initialized, readable storage without write authority. -/
def readOnly : Memory := {
  allocations := fun id => if id = 0 then some ⟨.callerStack, ⟨16, 1, []⟩, true, [16]⟩ else none
  cells := fun _ _ => ⟨0, true⟩
  views := [⟨0, 0, 16, true, false⟩]
  nextIdentity := 1 }

theorem readOnly_formed : readOnly.WellFormed := by
  refine {
    allocations := fun id allocation found => ?_
    views := fun view member => ?_
    slots := fun _ _ _ held => nomatch held
    pools := fun _ member => nomatch member
    collections := fun _ _ held => nomatch held
    frameLabels := .of_unlabeled fun id _ found _ kind => by
      cases id <;> cases found <;> cases kind }
  · by_cases zero : id = 0
    · subst zero
      simp only [readOnly, ite_true, Option.some.injEq] at found
      subst found
      exact ⟨by decide, by decide, by simp, by simp⟩
    · simp [readOnly, zero] at found
  · simp only [readOnly, List.mem_singleton] at member
    subst member
    exact ⟨_, rfl, by decide⟩

/-- `pairContract` without the write authority that `newobj` supplies. -/
def unguardedContract : MethodContract PairInput Unit :=
  { pairContract with pre := fun input m => m.WellFormed ∧ read m input.this 16 1 = .ok (List.replicate 16 0) }

/-- Readable, zeroed storage is not enough: the constructor's first store faults without write authority. -/
theorem missing_authority_rejected : unguardedContract.Refuted Extracted.program pair :=
  .of_fault (input := ⟨⟨0, 0⟩, 0, 0⟩) (initial := readOnly) ⟨readOnly_formed, rfl⟩ (by decide)
    (rfl : invoke Extracted.program 8 pair (unguardedContract.args ⟨⟨0, 0⟩, 0, 0⟩) readOnly =
      .error ⟨2, 2, .memory .unwritable (.address ⟨0, 0⟩) 8⟩)

/-- `Logged(ref ulong log, ulong value) { log = 1; Value = value; }` -/
@[cil_code] def logged : CIL.Method := { environment := Extracted.fieldEnvironment, returnsValue := false, locals := [], code :=
  [.ldarg 1, .ldc_i8 1, .stind .i8, .ldarg 0, .ldarg 2, .stfld Extracted.loggedValue, .ret] }
@[cil_code] def loggedProgram : CIL.Program := [logged]

structure LoggedInput where
  this : Reference
  log : Reference
  value : CIL.W64

/-- Claims the constructor writes only its own 8 bytes. -/
def loggedContract : MethodContract LoggedInput Unit where
  args input := [.reference (.address input.this), .reference (.address input.log), .scalar (.i64 input.value)]
  results _ := []
  pre input m := m.WellFormed ∧ access m input.this 8 1 true = .ok () ∧ access m input.log 8 1 true = .ok ()
  footprint input := [(input.this, 8)]
  post input _ final _ := read final input.this 8 1 = .ok (numberBytes input.value.toNat 8)

/-- One writable allocation holding the struct at offset 0 and `log` at offset 8. -/
def shared : Memory := { readOnly with views := [⟨0, 0, 16, true, true⟩] }

theorem shared_formed : shared.WellFormed where
  allocations := readOnly_formed.allocations
  slots := readOnly_formed.slots
  pools := readOnly_formed.pools
  collections := readOnly_formed.collections
  frameLabels := readOnly_formed.frameLabels
  views view member := by
    simp only [shared, List.mem_singleton] at member
    subst member
    exact ⟨_, rfl, by decide⟩

/-- The write through `log` lands outside the footprint, so the contract is refuted by a concrete run. -/
theorem stray_write_rejected : loggedContract.Refuted loggedProgram 0 :=
  .of_return (input := ⟨⟨0, 0⟩, ⟨0, 8⟩, 0⟩) (initial := shared) ⟨shared_formed, rfl, rfl⟩
    (rfl : invoke loggedProgram 8 0 (loggedContract.args ⟨⟨0, 0⟩, ⟨0, 8⟩, 0⟩) shared = .ok _) <| by
  rintro ⟨framed, -⟩
  have kept := framed.cells 0 (by decide) 8 (by simp [Outside, loggedContract])
  exact absurd kept (by decide)

/-- Reads back only `Low`, half of the 16-byte storage. -/
def halfContract : MethodContract PairInput Unit :=
  { pairContract with post := fun input _ final _ => read final input.this 8 1 = .ok (numberBytes input.low.toNat 8) }

theorem half_constructs : halfContract.Constructs 8 PairInput.this fun input _ => numberBytes input.low.toNat 8 :=
  ⟨fun _ => rfl, fun _ _ _ _ readback => readback⟩

/-- Storage whose first 8 bytes alone are initialized. -/
def lowInitialized : Memory := { readOnly with cells := fun _ offset => ⟨0, decide (offset < 8)⟩ }

/-- An 8-byte readback cannot supply the full 16-byte readback a `Pair` site needs. -/
theorem half_width_rejected (value : PairInput → Unit → List (BitVec 8)) :
    ¬ halfContract.Constructs 16 PairInput.this value := by
  intro constructs
  have readback := constructs.readback ⟨⟨0, 0⟩, 0, 0⟩ lowInitialized lowInitialized () rfl
  have uninitialized : read lowInitialized ⟨0, 0⟩ 16 1 = .error .uninitialized := rfl
  nomatch uninitialized.symm.trans readback

set_option pp.mvars false in
/--
⊢ some (CIL.Link.aggregate 2 16) = some (CIL.Link.aggregate 2 8)
-/
#guard_msgs (substring := true) in
/-- The tactic refuses an 8-byte constructor contract at the 16-byte `newobj` site. -/
example (halfHolds : halfContract.Holds Extracted.program pair) : rootContract.Holds Extracted.program root := by
  rintro ⟨x, y⟩ m formed
  dsimp only [rootContract, MethodContract.Returns] at *
  cil_contract_steps []
  cil_contract_construct halfHolds half_constructs (fun this => ⟨this, x, y⟩) []

end Rejected

/-- The library sequential word-field contract proves `Word`'s four-field constructor directly. -/
theorem word_fields_library_holds :
    (wordFieldsContract 4).Holds Extracted.program word :=
  wordFieldsContract_holds (fields := [Extracted.limb0, Extracted.limb1, Extracted.limb2,
    Extracted.limb3]) word.found
    { nonempty := by decide
      code := rfl
      locals := rfl
      localKinds := rfl
      parameterHomes := rfl
      opaqueVectorLocals := rfl
      returnsValue := rfl
      returnNarrow := rfl
      shapes := fun i hi => by
        have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by simp at hi; omega
        rcases h with rfl | rfl | rfl | rfl <;> rfl
      plainThis := rfl
      plainWords := fun i hi => by
        have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by simp at hi; omega
        rcases h with rfl | rfl | rfl | rfl <;> rfl }

/-- `ConstructStorage.store_output` writes constructed bytes to a caller output and closes the
    temporary's frame with readback and confinement. -/
theorem construct_store_output_round_trip {memory updated final : Memory}
    {temporary output : Reference} {bytes : List (BitVec 8)}
    (storage : ConstructStorage memory updated temporary 32)
    (framed : Confined [(temporary, 32)] updated final)
    (writable : access memory output 32 1 true = .ok ())
    (old : output.allocation < memory.nextIdentity)
    (sized : bytes.length = 32) :
    ∃ stored,
      write final output bytes 1 = .ok stored ∧
      form final output = .ok output ∧
      Confined [(output, 32)] memory
        (leaveFrame ⟨memory.nextIdentity, [], [temporary.allocation], 0, []⟩ stored) ∧
      read (leaveFrame ⟨memory.nextIdentity, [], [temporary.allocation], 0, []⟩ stored)
        output 32 1 = .ok bytes :=
  storage.store_output (frame := { activation := memory.nextIdentity, locals := [], owned := [] })
    framed writable old sized (fun _ h => nomatch h)

/-- `ConstructStorage.fresh_le` and `grown` expose allocation-identity bounds to `omega`. -/
theorem construct_fresh_omega {memory updated : Memory} {temporary : Reference}
    (storage : ConstructStorage memory updated temporary 32) :
    memory.nextIdentity ≤ temporary.allocation ∧ memory.nextIdentity ≤ updated.nextIdentity :=
  ⟨storage.fresh_le, storage.grown⟩

/-- When no `Memory.WellFormed` evidence is in scope, `cil_contract_construct` leaves the
    `wellFormed` side goal open rather than failing or silently dropping it. -/
theorem wellFormed_stays_open_when_absent (lowHolds : Defaults.lowContract.Holds Defaults.program 1)
    (x : CIL.W64) (m : Memory) (lateFormed : True → m.WellFormed) :
    WP (Execution (fun fuel => run Defaults.program fuel 0 1 [.scalar (.i64 x)]
      ⟨0, [], [], 0, []⟩ [.scalar (.i64 x)] m))
      (fun result => result.2 = [.scalar (.i64 0)]) := by
  cil_contract_construct lowHolds Defaults.low_constructs (fun this => ⟨this, x⟩) []
  case wellFormed => exact lateFormed trivial
  intro t _ _ _ _ _ _
  have size : (Defaults.lowBytes ⟨t, x⟩).length = 16 := by simp [Defaults.lowBytes, numberBytes]
  have high : ((Defaults.lowBytes ⟨t, x⟩).drop 8).take 8 = List.replicate 8 0 := by
    simp [Defaults.lowBytes, numberBytes, List.take_of_length_le]
  have zero : BitVec.ofNat 64 (byteNumber (List.replicate 8 (0 : BitVec 8))) = 0 := by decide
  cil_contract_steps [size, high, zero]
  rfl

/-- When the context does not bound the frame's activation, `cil_contract_construct` leaves the
    bound under the plain tag `issued`, which the library lists among its obligations. -/
theorem issued_stays_open_when_absent (lowHolds : Defaults.lowContract.Holds Defaults.program 1)
    (x : CIL.W64) (m : Memory) (formed : m.WellFormed) (activation : Nat)
    (late : True → activation ≤ m.nextIdentity) :
    WP (Execution (fun fuel => run Defaults.program fuel 0 1 [.scalar (.i64 x)]
      ⟨activation, [], [], 0, []⟩ [.scalar (.i64 x)] m))
      (fun result => result.2 = [.scalar (.i64 0)]) := by
  cil_contract_construct lowHolds Defaults.low_constructs (fun this => ⟨this, x⟩) []
  run_tac do
    let tag ← (← Lean.Elab.Tactic.getMainGoal).getTag
    unless tag == `issued && obligationOf? tag == some `issued do
      throwError "The activation bound has the tag {tag}"
  case issued => exact late trivial
  intro t _ _ _ _ _ _
  have size : (Defaults.lowBytes ⟨t, x⟩).length = 16 := by simp [Defaults.lowBytes, numberBytes]
  have high : ((Defaults.lowBytes ⟨t, x⟩).drop 8).take 8 = List.replicate 8 0 := by
    simp [Defaults.lowBytes, numberBytes, List.take_of_length_le]
  have zero : BitVec.ofNat 64 (byteNumber (List.replicate 8 (0 : BitVec 8))) = 0 := by decide
  cil_contract_steps [size, high, zero]
  rfl

#print axioms issued_stays_open_when_absent

/-- Constructor contract with an extra non-storage precondition (`input.low ≠ 0`). -/
private def nonzeroLowContract : MethodContract Defaults.LowInput Unit where
  args input := [.reference (.address input.this), .scalar (.i64 input.low)]
  results _ := []
  pre input m := input.low ≠ 0 ∧ m.WellFormed ∧ access m input.this 16 1 true = .ok () ∧
    read m input.this 16 1 = .ok (List.replicate 16 0)
  footprint input := [(input.this, 16)]
  post input _ final _ := read final input.this 16 1 = .ok (Defaults.lowBytes input)

private theorem nonzeroLow_constructs :
    nonzeroLowContract.Constructs 16 Defaults.LowInput.this
      fun input _ => Defaults.lowBytes input :=
  ⟨fun _ => rfl, fun _ _ _ _ readback => readback⟩

/-- When a constructor's `precondition` requires an extra domain condition not derivable from
    `ConstructStorage`, `cil_contract_construct` leaves `case precondition` untouched for the
    caller rather than failing or partially mutating the goal. -/
theorem precondition_stays_open_when_unproved
    (hNonzero : nonzeroLowContract.Holds Defaults.program 1)
    (x : CIL.W64) (m : Memory) (formed : m.WellFormed) (lateNz : True → x ≠ 0) :
    WP (Execution (fun fuel => run Defaults.program fuel 0 1 [.scalar (.i64 x)]
      ⟨0, [], [], 0, []⟩ [.scalar (.i64 x)] m))
      (fun result => result.2 = [.scalar (.i64 0)]) := by
  have _ := formed
  cil_contract_construct hNonzero nonzeroLow_constructs (fun this => ⟨this, x⟩) []
  case precondition =>
    exact fun _ _ storage => ⟨lateNz trivial, storage.formed, storage.writable, storage.zeroed⟩
  intro t _ _ _ _ _ _
  have size : (Defaults.lowBytes ⟨t, x⟩).length = 16 := by simp [Defaults.lowBytes, numberBytes]
  have high : ((Defaults.lowBytes ⟨t, x⟩).drop 8).take 8 = List.replicate 8 0 := by
    simp [Defaults.lowBytes, numberBytes, List.take_of_length_le]
  have zero : BitVec.ofNat 64 (byteNumber (List.replicate 8 (0 : BitVec 8))) = 0 := by decide
  cil_contract_steps [size, high, zero]
  rfl

/-- `cil_contract_construct` closes `wellFormed` after a `CallResult` without any hand
    `enterFrame` in scope (propagating `WellFormed` through `CallResult.wellFormed`) and closes
    `wordFieldsContract`'s `words.length = 4` precondition automatically. -/
theorem construct_closes_wellFormed_after_call_and_length_precondition
    (wordHolds : (wordFieldsContract 4).Holds Extracted.program word)
    (m afterCall : Memory) (x y : CIL.W64)
    (valid : ValidCall m [] [])
    (prior : CallResult (MethodContract.mk (Input := Unit) (Output := Unit)
      (fun _ => []) (fun _ => []) (fun _ _ => True) (fun _ => []) (fun _ _ _ _ => True))
      Extracted.program 0 () m afterCall ()) :
    WP (Execution (fun fuel => run Extracted.program fuel root 10
      [.scalar (.i64 x), .scalar (.i64 y)] ⟨0, [], [], 0, []⟩
      [.scalar (.i64 x), .scalar (.i64 2#64), .scalar (.i64 1#64), .scalar (.i64 y),
       .scalar (.i64 y)] afterCall))
      (fun result => result.2 = [.scalar (.i64 (y + x))]) := by
  have _ := valid
  have _ := prior
  cil_contract_construct wordHolds (wordFieldsContract_constructs 4 (by decide))
    (fun this => (this, [y, 1#64, 2#64, x])) []
  intro t _ _ _ _ _ _
  have size : (sequentialWordBytes [y, 1#64, 2#64, x]).length = 32 := by
    simp [sequentialWordBytes, numberBytes_length]
  have top : ((sequentialWordBytes [y, 1#64, 2#64, x]).drop 24).take 8 = numberBytes x.toNat 8 := by
    simp only [sequentialWordBytes, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [List.drop_append, List.drop_eq_nil_of_le (by simp [numberBytes_length]),
      numberBytes_length, List.drop_append,
      List.drop_eq_nil_of_le (by simp [numberBytes_length]), numberBytes_length,
      List.drop_left' (numberBytes_length _ _)]
    simp [numberBytes_length, List.take_of_length_le]
  cil_contract_steps [size, top, decode_word64]
  rfl

/-- Method that constructs a 32-byte word aggregate and stores it via `stobj` directly into a
    caller output reference (`store_constructed` pattern). -/
private def wordTypeRef : CIL.Extraction.TypeExpr :=
  .aggregate "Constructs.Word" 1

cil_value_shape Extracted.fieldEnvironment wordTypeRef

@[cil_code] private def constructAndStobj32Method : CIL.Method := {
  environment := Extracted.fieldEnvironment
  returnsValue := false
  locals := []
  code := [
    .ldarg 0,
    .ldarg 1, .ldarg 2, .ldarg 3, .ldarg 4,
    .newobj (.arity 4),
    .stobj wordTypeRef,
    .ret]
  links := [(5, .aggregate 1 32)] }

/-- After `cil_contract_construct`, a 32-byte aggregate `stobj` of the constructed
    `sequentialWordBytes` into a valid caller output steps automatically in one walk without a
    manual `store_output` lemma. -/
theorem construct_then_stobj_32_into_valid_output_steps_in_one_walk
    (wordHolds : (wordFieldsContract 4).Holds [constructAndStobj32Method, Extracted.method1] 1)
    (caller : Memory) (outRef : Reference) (w0 w1 w2 w3 : CIL.W64)
    (valid : ValidCall caller [] [⟨outRef, 32⟩]) :
    WP (Execution (fun fuel => invoke [constructAndStobj32Method, Extracted.method1] fuel 0
      [.reference (.address outRef), .scalar (.i64 w0), .scalar (.i64 w1),
       .scalar (.i64 w2), .scalar (.i64 w3)] caller))
      (fun result => result.2 = [] ∧
        read result.1 outRef 32 1 = .ok (sequentialWordBytes [w0, w1, w2, w3])) := by
  have _ := valid
  have hForm : form caller outRef = .ok outRef :=
    valid.output_formed ⟨outRef, 32⟩ (by simp)
  cil_contract_steps [hForm]
  cil_contract_construct wordHolds (wordFieldsContract_constructs 4 (by decide))
    (fun this => (this, [w0, w1, w2, w3])) []
  intro t _ final _ storage built _
  cil_contract_steps []
  have outOld : outRef.allocation < caller.nextIdentity :=
    valid.output_bound (output := ⟨outRef, 32⟩) (by simp)
  have leftBelow := leaveFrame_preserves_memory_below
    ⟨caller.nextIdentity, [], [t.allocation], 0, []⟩ stored caller.nextIdentity (by
      intro id mem
      simp only [List.mem_singleton] at mem
      subst mem
      exact Nat.le_trans (Nat.le_succ _) storage.fresh_le)
  exact ⟨rfl, (leftBelow.read outRef outOld 32 1).trans readback⟩

/-- After `cil_contract_construct` and a 32-byte output `stobj` walk, `exposeWalkTailNames`
    automatically derives `frameLeaveBelow`, `frameReadback`, and `frameConfined` past the
    construct temporary so the proof closes in one line with no manual `leaveFrame` boilerplate. -/
theorem construct_stobj_32_exposes_frameLeaveBelow_frameReadback_and_frameConfined
    (wordHolds : (wordFieldsContract 4).Holds [constructAndStobj32Method, Extracted.method1] 1)
    (caller : Memory) (outRef : Reference) (w0 w1 w2 w3 : CIL.W64)
    (valid : ValidCall caller [] [⟨outRef, 32⟩]) :
    WP (Execution (fun fuel => invoke [constructAndStobj32Method, Extracted.method1] fuel 0
      [.reference (.address outRef), .scalar (.i64 w0), .scalar (.i64 w1),
       .scalar (.i64 w2), .scalar (.i64 w3)] caller))
      (fun result =>
        Confined [(outRef, 32)] caller result.1 ∧
        result.2 = [] ∧
        read result.1 outRef 32 1 = .ok (sequentialWordBytes [w0, w1, w2, w3])) := by
  have _ := valid
  have hForm : form caller outRef = .ok outRef :=
    valid.output_formed ⟨outRef, 32⟩ (by simp)
  cil_contract_steps [hForm]
  cil_contract_construct wordHolds (wordFieldsContract_constructs 4 (by decide))
    (fun this => (this, [w0, w1, w2, w3])) []
  intro t _ final _ storage built _
  cil_contract_steps []
  have _ : MemoryBelow caller.nextIdentity stored
      (leaveFrame ⟨caller.nextIdentity, [], [t.allocation], 0, []⟩ stored) := frameLeaveBelow
  exact ⟨frameConfined, rfl, frameReadback⟩

/-- Method that constructs a 32-byte word aggregate into a frame-owned temporary and returns a
    scalar without writing to caller memory (`Confined []` shape). -/
@[cil_code] private def constructAndReturnZeroMethod : CIL.Method := {
  environment := Extracted.fieldEnvironment
  returnsValue := true
  locals := []
  code := [
    .ldarg 0, .ldarg 1, .ldarg 2, .ldarg 3,
    .newobj (.arity 4),
    .pop, .ldc_i8 0, .ret]
  links := [(4, .aggregate 1 32)] }

/-- When a method allocates a `ConstructStorage` temporary and writes nothing to caller memory,
    `exposeWalkTailNames` derives `frameConfined : Confined [] caller (leaveFrame ...)` across
    the construct temporary automatically. -/
theorem construct_temporary_without_caller_write_exposes_empty_frameConfined
    (wordHolds : (wordFieldsContract 4).Holds [constructAndReturnZeroMethod, Extracted.method1] 1)
    (caller : Memory) (w0 w1 w2 w3 : CIL.W64)
    (valid : ValidCall caller [] []) :
    WP (Execution (fun fuel => invoke [constructAndReturnZeroMethod, Extracted.method1] fuel 0
      [.scalar (.i64 w0), .scalar (.i64 w1), .scalar (.i64 w2), .scalar (.i64 w3)] caller))
      (fun result =>
        Confined [] caller result.1 ∧
        result.2 = [.scalar (.i64 0)]) := by
  have _ := valid
  cil_contract_steps []
  cil_contract_construct wordHolds (wordFieldsContract_constructs 4 (by decide))
    (fun this => (this, [w0, w1, w2, w3])) []
  intro t _ final _ storage built _
  cil_contract_steps []
  exact ⟨frameConfined, rfl⟩

/-- A frameless four-limb constructor steps directly from `(formed, writable)` with no manual
    `ValidCall` wrapper and exposes `frameConfined` and `frameReadback` so `cil_contract_returns`
    closes the contract directly. -/
theorem frameless_four_limb_constructor_steps_from_writable_and_returns :
    wordContract.Holds Extracted.program word := by
  intro input caller ⟨formed, writable⟩
  have _ := formed; have _ := writable
  cil_contract_steps [wordBody]
  cil_contract_returns

/-- Consumer-style non-reducible 32-byte encoding with a separate length lemma. -/
private def consumerLimbBytes (w0 w1 w2 w3 : CIL.W64) : List (BitVec 8) :=
  numberBytes w0.toNat 8 ++ numberBytes w1.toNat 8 ++
    numberBytes w2.toNat 8 ++ numberBytes w3.toNat 8

private theorem consumerLimbBytes_length (w0 w1 w2 w3 : CIL.W64) :
    (consumerLimbBytes w0 w1 w2 w3).length = 32 := by
  simp [consumerLimbBytes, numberBytes]

/-- Contract whose readback uses the non-reducible consumer encoding `consumerLimbBytes`. -/
private def consumerWordContract :
    MethodContract (Reference × CIL.W64 × CIL.W64 × CIL.W64 × CIL.W64) Unit where
  args input :=
    [.reference (.address input.1), .scalar (.i64 input.2.1), .scalar (.i64 input.2.2.1),
     .scalar (.i64 input.2.2.2.1), .scalar (.i64 input.2.2.2.2)]
  results _ := []
  pre input m := m.WellFormed ∧ access m input.1 32 1 true = .ok ()
  footprint input := [(input.1, 32)]
  post input _ final _ :=
    read final input.1 32 1 =
      .ok (consumerLimbBytes input.2.1 input.2.2.1 input.2.2.2.1 input.2.2.2.2)

private theorem consumerWordContract_constructs :
    consumerWordContract.Constructs 32 Prod.fst fun input _ =>
      consumerLimbBytes input.2.1 input.2.2.1 input.2.2.2.1 input.2.2.2.2 :=
  ⟨fun _ => rfl, fun _ _ _ _ readback => readback⟩

/-- `cil_contract_construct` followed by a 32-byte `stobj` with a consumer-defined byte helper,
    a `List.map` output view, and an unreduced `{ reference := outRef, width := 32 }.reference`
    exposes `frameConfined` and concrete-width-32 `frameReadback` and closes via
    `cil_contract_returns`. -/
theorem construct_stobj_32_consumer_bytes_and_map_view
    (wordHolds : consumerWordContract.Holds [constructAndStobj32Method, Extracted.method1] 1)
    (caller : Memory) (outRef : Reference) (w0 w1 w2 w3 : CIL.W64)
    (valid : ValidCall caller [] (List.map (fun r => ArgumentView.mk r 32) [outRef])) :
    WP (Execution (fun fuel => invoke [constructAndStobj32Method, Extracted.method1] fuel 0
      [.reference (.address outRef), .scalar (.i64 w0), .scalar (.i64 w1),
       .scalar (.i64 w2), .scalar (.i64 w3)] caller))
      (fun result =>
        Confined [(outRef, 32)] caller result.1 ∧
        result.2 = [] ∧
        read result.1 outRef 32 1 = .ok (consumerLimbBytes w0 w1 w2 w3)) := by
  have _ := valid
  cil_contract_steps []
  cil_contract_construct wordHolds consumerWordContract_constructs
    (fun this => (this, w0, w1, w2, w3)) []
  intro t _ final _ storage built _
  cil_contract_steps [consumerLimbBytes_length]
  cil_contract_returns

#print axioms frameless_four_limb_constructor_steps_from_writable_and_returns
#print axioms consumerLimbBytes_length
#print axioms consumerWordContract_constructs
#print axioms construct_stobj_32_consumer_bytes_and_map_view
#print axioms construct_temporary_without_caller_write_exposes_empty_frameConfined

#print axioms precondition_stays_open_when_unproved
#print axioms construct_closes_wellFormed_after_call_and_length_precondition
#print axioms construct_then_stobj_32_into_valid_output_steps_in_one_walk
#print axioms construct_stobj_32_exposes_frameLeaveBelow_frameReadback_and_frameConfined

#print axioms pair_holds
#print axioms word_holds
#print axioms word_fields_library_holds
#print axioms construct_store_output_round_trip
#print axioms construct_fresh_omega
#print axioms root_holds
#print axioms root_correct
#print axioms Defaults.low_holds
#print axioms Defaults.caller_holds
#print axioms Defaults.caller_correct
#print axioms Rejected.missing_authority_rejected
#print axioms Rejected.stray_write_rejected
#print axioms Rejected.half_width_rejected
#print axioms wellFormed_stays_open_when_absent

end Tests.ConstructContract
