/-!
# Lists the kernel evaluates cheaply

The extraction checkers are decided by kernel reduction over byte and name lists. The compiled
recursion of `List.append`, `List.beq` and `List.elem` costs the kernel three to five times the
allocations of a direct recursor, so the checkers use the recursor forms defined here. Each form
is proved equal to its core function, which compiled code runs instead. The module imports only
the prelude, so a generated image module can load it.
-/

namespace CIL.Extraction

/-- The same value behind a definition. Where one recursor step leads straight to the next, the
    kernel recurses once per item; unfolding a definition between them keeps its depth constant. -/
def resume {α : Type u} (value : α) : α := value

/-- `front ++ back`. The operator associates to the right, so a chain visits each segment once. -/
noncomputable def joined {α : Type u} (front back : List α) : List α :=
  List.rec back (fun item _ rest => item :: rest) front

@[inherit_doc] infixr:65 " +++ " => joined

/-- Both orders of evaluation give the same list. -/
@[simp] theorem joined_eq {α : Type u} (front back : List α) : front +++ back = front ++ back := by
  induction front with
  | nil => rfl
  | cons item rest ih => exact congrArg (item :: ·) ih

#print axioms joined_eq

/-- Compiled code runs the core append. -/
@[csimp] theorem joined_eq_append : @joined = @List.append := by
  funext α front back
  exact joined_eq front back

#print axioms joined_eq_append

/-- Whether two lists of numbers are equal. -/
noncomputable def sameNumbers (left : List Nat) : List Nat → Bool :=
  List.rec (fun right => List.rec true (fun _ _ _ => false) right)
    (fun item _ same right =>
      List.rec false
        (fun other rest _ => Bool.rec false (resume (same rest)) (Nat.beq item other)) right)
    left

/-- A number equals itself, by a proof without axioms. -/
private theorem beq_self : ∀ number : Nat, Nat.beq number number = true
  | 0 => rfl
  | number + 1 => beq_self number

/-- The comparison accepts exactly equal lists. The proof uses no axiom, so a decision that runs
    the comparison adds none to a theorem. -/
theorem sameNumbers_iff (left right : List Nat) : sameNumbers left right = true ↔ left = right := by
  constructor
  · induction left generalizing right with
    | nil =>
      cases right with
      | nil => exact fun _ => rfl
      | cons => exact fun same => Bool.noConfusion same
    | cons item rest ih =>
      cases right with
      | nil => exact fun same => Bool.noConfusion same
      | cons other tail =>
        change (Bool.rec false (sameNumbers rest tail) (Nat.beq item other) : Bool) = true → _
        cases same : Nat.beq item other with
        | false => exact fun impossible => Bool.noConfusion impossible
        | true =>
          intro tails
          cases Nat.eq_of_beq_eq_true same
          exact congrArg (item :: ·) (ih tail tails)
  · intro equal
    subst equal
    induction left with
    | nil => rfl
    | cons item rest ih =>
      change (Bool.rec false (sameNumbers rest rest) (Nat.beq item item) : Bool) = true
      rw [beq_self]
      exact ih

#print axioms sameNumbers_iff

/-- The core list equality, which compiled comparisons run. -/
def sameNumbersCompiled (left right : List Nat) : Bool := left == right

/-- Compiled code runs the core list equality. -/
@[csimp] theorem sameNumbers_eq_compiled : sameNumbers = sameNumbersCompiled := by
  funext left right
  rw [Bool.eq_iff_iff, sameNumbers_iff]
  exact (beq_iff_eq (a := left) (b := right)).symm

#print axioms sameNumbers_eq_compiled

namespace KernelDecisions

/-- Number lists are compared by `sameNumbers` in the checkers, which open this namespace. A module
    that opens only `CIL.Extraction` keeps the core comparisons in its own statements. -/
scoped instance (priority := high) numbersBEq : BEq (List Nat) := ⟨sameNumbers⟩

/-- The comparison is equality, so the core lemmas about `==` apply to it. -/
scoped instance (priority := high) numbersLawfulBEq : LawfulBEq (List Nat) where
  eq_of_beq same := (sameNumbers_iff _ _).mp same
  rfl := (sameNumbers_iff _ _).mpr rfl

/-- Equations between number lists are decided by the same comparison. -/
scoped instance (priority := high) numbersDecidableEq : DecidableEq (List Nat) := fun left right =>
  decidable_of_decidable_of_iff (p := sameNumbers left right = true) (sameNumbers_iff left right)

end KernelDecisions

/-- Whether two UTF-8 byte lists are equal, compared by their numbers. -/
noncomputable def sameUnits (left : List UInt8) : List UInt8 → Bool :=
  List.rec (fun right => List.rec true (fun _ _ _ => false) right)
    (fun unit _ same right => List.rec false
      (fun other rest _ => Bool.rec false (resume (same rest))
        (Nat.beq unit.toBitVec.toFin.val other.toBitVec.toFin.val)) right)
    left

/-- A byte is determined by its number. -/
private theorem unit_ext : ∀ {unit other : UInt8},
    unit.toBitVec.toFin.val = other.toBitVec.toFin.val → unit = other
  | ⟨⟨⟨_, _⟩⟩⟩, ⟨⟨⟨_, _⟩⟩⟩, rfl => rfl

/-- The comparison accepts exactly equal byte lists, by a proof without axioms. -/
theorem sameUnits_iff (left right : List UInt8) : sameUnits left right = true ↔ left = right := by
  constructor
  · induction left generalizing right with
    | nil =>
      cases right with
      | nil => exact fun _ => rfl
      | cons => exact fun same => Bool.noConfusion same
    | cons unit rest ih =>
      cases right with
      | nil => exact fun same => Bool.noConfusion same
      | cons other tail =>
        change (Bool.rec false (sameUnits rest tail)
          (Nat.beq unit.toBitVec.toFin.val other.toBitVec.toFin.val) : Bool) = true → _
        cases same : Nat.beq unit.toBitVec.toFin.val other.toBitVec.toFin.val with
        | false => exact fun impossible => Bool.noConfusion impossible
        | true =>
          intro tails
          cases unit_ext (Nat.eq_of_beq_eq_true same)
          exact congrArg (unit :: ·) (ih tail tails)
  · intro equal
    subst equal
    induction left with
    | nil => rfl
    | cons unit rest ih =>
      change (Bool.rec false (sameUnits rest rest)
        (Nat.beq unit.toBitVec.toFin.val unit.toBitVec.toFin.val) : Bool) = true
      rw [beq_self]
      exact ih

#print axioms sameUnits_iff

/-- A string is determined by its UTF-8 bytes. -/
private theorem text_ext : ∀ {left right : String},
    left.toByteArray.data.toList = right.toByteArray.data.toList → left = right
  | ⟨⟨⟨_⟩⟩, _⟩, ⟨⟨⟨_⟩⟩, _⟩, rfl => rfl

/-- Two strings are equal exactly when their UTF-8 bytes agree. -/
noncomputable def textDecidable (left right : String) : Decidable (left = right) :=
  decidable_of_decidable_of_iff
    (p := sameUnits left.toByteArray.data.toList right.toByteArray.data.toList = true)
    ⟨fun same => text_ext ((sameUnits_iff _ _).mp same),
      fun equal => (sameUnits_iff _ _).mpr (equal ▸ rfl)⟩

#print axioms textDecidable

/-- Compiled comparisons use the native string equality. -/
@[csimp] theorem textDecidable_eq : textDecidable = String.decEq := by
  funext left right
  apply Subsingleton.elim

#print axioms textDecidable_eq

namespace KernelDecisions

/-- Equations between strings are decided by `textDecidable` in the checkers. -/
scoped instance (priority := high) textDecidableEq : DecidableEq String := textDecidable

end KernelDecisions

/-- Whether `text` starts with `pattern`. -/
noncomputable def startsWithUnits (pattern : List UInt8) : List UInt8 → Bool :=
  List.rec (fun _ => true)
    (fun unit _ rest text => List.rec false
      (fun other tail _ => Bool.rec false (resume (rest tail))
        (Nat.beq unit.toBitVec.toFin.val other.toBitVec.toFin.val)) text)
    pattern

/-- The recursor form is the core prefix test. -/
@[simp] theorem startsWithUnits_eq (pattern text : List UInt8) :
    startsWithUnits pattern text = pattern.isPrefixOf text := by
  induction pattern generalizing text with
  | nil => simp [startsWithUnits]
  | cons unit rest ih =>
    cases text with
    | nil => rfl
    | cons other tail =>
      change (Bool.rec false (startsWithUnits rest tail)
        (Nat.beq unit.toBitVec.toFin.val other.toBitVec.toFin.val) : Bool) = _
      rw [ih, List.isPrefixOf_cons_cons]
      cases same : Nat.beq unit.toBitVec.toFin.val other.toBitVec.toFin.val with
      | false =>
        have different : unit ≠ other := fun equal => by
          subst equal
          exact Nat.ne_of_beq_eq_false same rfl
        simp [different]
      | true =>
        have equal : unit = other := UInt8.toNat_inj.mp (Nat.eq_of_beq_eq_true same)
        simp [equal]

#print axioms startsWithUnits_eq

/-- The core prefix test, which compiled code runs. -/
def startsWithUnitsCompiled (pattern text : List UInt8) : Bool := pattern.isPrefixOf text

/-- Compiled code runs the core prefix test. -/
@[csimp] theorem startsWithUnits_eq_compiled : startsWithUnits = startsWithUnitsCompiled := by
  funext pattern text
  exact startsWithUnits_eq pattern text

#print axioms startsWithUnits_eq_compiled

/-- The numbers of UTF-8 bytes. -/
noncomputable def unitNumbers (units : List UInt8) : List Nat :=
  List.rec [] (fun unit _ rest => unit.toBitVec.toFin.val :: rest) units

/-- The recursor form is the core map. -/
@[simp] theorem unitNumbers_eq (units : List UInt8) :
    unitNumbers units = units.map UInt8.toNat := by
  induction units with
  | nil => rfl
  | cons unit rest ih => exact congrArg (unit.toNat :: ·) ih

#print axioms unitNumbers_eq

/-- `unitNumbers` as a core map, which compiled code runs. -/
def unitNumbersCompiled (units : List UInt8) : List Nat := units.map UInt8.toNat

/-- Compiled code runs the core map. -/
@[csimp] theorem unitNumbers_eq_compiled : unitNumbers = unitNumbersCompiled := by
  funext units
  exact unitNumbers_eq units

#print axioms unitNumbers_eq_compiled

/-- Numbers as UTF-8 bytes. -/
noncomputable def numberUnits (numbers : List Nat) : List UInt8 :=
  List.rec [] (fun number _ rest => UInt8.ofNat number :: rest) numbers

/-- The recursor form is the core map. -/
@[simp] theorem numberUnits_eq (numbers : List Nat) :
    numberUnits numbers = numbers.map UInt8.ofNat := by
  induction numbers with
  | nil => rfl
  | cons number rest ih => exact congrArg (UInt8.ofNat number :: ·) ih

#print axioms numberUnits_eq

/-- `numberUnits` as a core map, which compiled code runs. -/
def numberUnitsCompiled (numbers : List Nat) : List UInt8 := numbers.map UInt8.ofNat

/-- Compiled code runs the core map. -/
@[csimp] theorem numberUnits_eq_compiled : numberUnits = numberUnitsCompiled := by
  funext numbers
  exact numberUnits_eq numbers

#print axioms numberUnits_eq_compiled

/-- Whether `number` is in `numbers`. -/
noncomputable def listsNumber (number : Nat) (numbers : List Nat) : Bool :=
  List.rec false (fun item _ found => Bool.rec (resume found) true (Nat.beq number item)) numbers

/-- The search finds exactly the members. -/
theorem listsNumber_iff (number : Nat) (numbers : List Nat) :
    listsNumber number numbers = true ↔ number ∈ numbers := by
  induction numbers with
  | nil => simp [listsNumber]
  | cons item rest ih =>
    change (Bool.rec (listsNumber number rest) true (Nat.beq number item) : Bool) = true ↔ _
    cases same : Nat.beq number item with
    | false =>
      have different : number ≠ item := Nat.ne_of_beq_eq_false same
      simp [different, ih]
    | true =>
      have equal : number = item := Nat.eq_of_beq_eq_true same
      simp [equal]

#print axioms listsNumber_iff

/-- The core list search, which compiled membership runs. -/
def listsNumberCompiled (number : Nat) (numbers : List Nat) : Bool := numbers.elem number

/-- Compiled code runs the core search. -/
@[csimp] theorem listsNumber_eq_compiled : listsNumber = listsNumberCompiled := by
  funext number numbers
  rw [Bool.eq_iff_iff, listsNumber_iff]
  exact List.elem_iff.symm

#print axioms listsNumber_eq_compiled

/-- Membership of a number, such as an opcode in a family, is decided by `listsNumber`. A checker
    module selects this decision with `attribute [local instance high]`. -/
@[reducible] def numberMemDecidable (number : Nat) (numbers : List Nat) :
    Decidable (number ∈ numbers) :=
  decidable_of_decidable_of_iff (p := listsNumber number numbers = true)
    (listsNumber_iff number numbers)

/-- A Boolean condition of an `if` decides itself. The core decision compares it with `true`, which
    costs the kernel four further unfoldings at every branch. A checker module selects this
    decision with `attribute [local instance high]`. -/
@[reducible] def conditionDecidable (condition : Bool) : Decidable (condition = true) where
  decide := condition
  reflects_decide := match condition with
    | true => rfl
    | false => Bool.noConfusion

/-- The number of items of a list. -/
noncomputable def measured {α : Type u} (items : List α) : Nat :=
  List.rec 0 (fun _ _ count => Nat.succ count) items

/-- The recursor form is the core length. -/
@[simp] theorem measured_eq {α : Type u} (items : List α) : measured items = items.length := by
  induction items with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

#print axioms measured_eq

/-- Compiled code runs the core length. -/
@[csimp] theorem measured_eq_length : @measured = @List.length := by
  funext α items
  exact measured_eq items

#print axioms measured_eq_length

/-- Whether every number fits in a byte. -/
noncomputable def allBytes (numbers : List Nat) : Bool :=
  List.rec true (fun number _ rest => Bool.rec false (resume rest) (Nat.blt number 256)) numbers

/-- `allBytes` as a core list predicate, which compiled code runs. -/
def allBytesCompiled (numbers : List Nat) : Bool := numbers.all (· < 256)

/-- Compiled code runs the core list predicate. -/
@[csimp] theorem allBytes_eq_compiled : allBytes = allBytesCompiled := by
  funext numbers
  induction numbers with
  | nil => rfl
  | cons number rest ih =>
    change (Bool.rec false (allBytes rest) (Nat.blt number 256) : Bool) = _
    rw [ih]
    cases small : Nat.blt number 256 with
    | true => simp_all [allBytesCompiled, Nat.blt_eq]
    | false =>
      have large : ¬ number < 256 := fun bound => by simp [Nat.blt_eq.mpr bound] at small
      simp [allBytesCompiled, large]

#print axioms allBytes_eq_compiled

/-- The recursor form is the core list predicate. -/
@[simp] theorem allBytes_eq (numbers : List Nat) : allBytes numbers = numbers.all (· < 256) :=
  congrFun allBytes_eq_compiled numbers

#print axioms allBytes_eq

end CIL.Extraction
