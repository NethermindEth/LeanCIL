import CIL.Extraction.Generics

open CIL CIL.Extraction

namespace Tests.ExtractionParameters

/-- A fixed-index load has no operand; an indexed argument instruction must carry its index. -/
theorem argument_opcodes_reject_wrong_operands :
    ([2, 3, 4, 5].all fun opcode => (argumentOperation ⟨0, opcode, .argument 0⟩).isNone) ∧
    ([14, 15, 16, 65033, 65034, 65035].all fun opcode =>
      (argumentOperation ⟨0, opcode, .none⟩).isNone) := by decide +kernel
#print axioms argument_opcodes_reject_wrong_operands

def raw : RawArguments := {
  arguments := List.replicate 4 (.field .unsigned32)
  locals := [.field .unsigned64]
  code := [.load 0, .store 3, .address 1, .load 3] }
def reachable : List Bool := [true, true, true, true]
def method : Method := {
  code := [.ldarg 0, .starg 3, .ldarga 1, .ldarg 3]
  locals := [.i64 0], localKinds := [.word64]
  parameterHomes := [(1, .word32), (3, .word32)]
  returnsValue := true }

example : requiredHomeIndices raw reachable = [1, 3] := by decide
example : ParameterHomesValid #[] raw reachable method := by decide
example : validateParameterHomes #[] raw reachable { method with parameterHomes := [] } = false := by decide
example : validateParameterHomes #[] raw reachable
    { method with parameterHomes := [(3, .word32), (1, .word32)] } = false := by decide
-- A homed argument is stored, addressed and loaded by its own index, never as its home slot.
example : validateParameterHomes #[] raw reachable
    { method with code := [.ldarg 0, .stloc 2, .ldarga 1, .ldarg 3] } = false := by decide
example : validateParameterHomes #[] raw reachable
    { method with code := [.ldarg 0, .starg 3, .ldloca 1, .ldarg 3] } = false := by decide
example : validateParameterHomes #[] raw reachable
    { method with code := [.ldarg 0, .starg 3, .ldarga 1, .ldloc 2] } = false := by decide
example : validateParameterHomes #[] raw reachable
    { method with code := [.ldarg 0, .starg 1, .ldarga 1, .ldarg 3] } = false := by decide
example : validateParameterHomes #[] raw reachable
    { method with code := [.ldarg 0, .starg 3, .ldarga 3, .ldarg 3] } = false := by decide
example : validateParameterHomes #[] raw reachable
    { method with localKinds := [.word32] } = false := by decide
example : validateParameterHomes #[] raw reachable
    { method with locals := [] } = false := by decide
example : validateParameterHomes #[] raw [true, true, true] method = false := by decide
example : validateArgumentOp raw reachable .other true (.ldloc 2) = false := by decide
example : validateArgumentOp raw reachable .other true (.ldarg 0) = false := by decide
example : validateArgumentOp raw reachable .other true (.starg 3) = false := by decide
example : validateArgumentOp raw reachable .other true (.ldarga 1) = false := by decide
-- A local operand must name one of the declared locals: two locals admit index 1 and reject 2.
def twoLocals : RawArguments := { raw with locals := [.field .unsigned64, .field .unsigned64] }
example : validateArgumentOpIn twoLocals [] .other true (.ldloc 1) = true := by decide
example : validateArgumentOpIn twoLocals [] .other true (.ldloc 2) = false := by decide
example : validateParameterHomes #[] { raw with code := [.load 0, .store 9, .address 1, .load 3] }
    reachable method = false := by decide

-- A Byte parameter is loaded by `ldarg` of its own index: the step narrows it from the declared
-- signature, so the evidence compares no narrowing. A homed parameter is loaded the same way,
-- and a misnumbered load is rejected.
def byteArgument : RawArguments :=
  { arguments := [.field .unsigned32, .field .unsigned8], locals := [], code := [.load 1] }
example : validateArgumentOpIn byteArgument [] (.load 1) true (.ldarg 1) = true := by decide
example : validateArgumentOpIn byteArgument [] (.load 1) true (.ldarg 0) = false := by decide
example : validateArgumentOpIn byteArgument [1] (.load 1) true (.ldarg 1) = true := by decide
example : validateArgumentOpIn byteArgument [1] (.load 1) true (.ldloc 0) = false := by decide
example : validateArgumentOpIn byteArgument [] (.store 1) true (.starg 1) = false := by decide

-- The address of a span parameter is `ldarga` of the parameter, whose step pushes the view its
-- home holds; the address of the home slot or a load in its place is rejected.
def spanArgument : RawArguments :=
  { arguments := [.span 4 true], locals := [], code := [.address 0] }
example : validateArgumentOpIn spanArgument [0] (.address 0) true (.ldarga 0) = true := by
  decide
example : validateArgumentOpIn spanArgument [0] (.address 0) true (.ldloca 0) = false := by
  decide
example : validateArgumentOpIn spanArgument [0] (.address 0) true (.ldarg 0) = false := by
  decide
-- An argument without a home has no address to take.
example : validateArgumentOpIn spanArgument [] (.address 0) true (.ldarga 0) = false := by
  decide

-- Dead argument stores create no home; their emitted site must be a hole.
def pruned : RawArguments := {
  arguments := [.field .unsigned32], locals := [], code := [.store 0, .load 0] }
example : ParameterHomesValid #[] pruned [false, true]
    { code := [.unadmitted 0x10, .ldarg 0], locals := [], returnsValue := true } := by decide
example : validateParameterHomes #[] pruned [false, true]
    { code := [.starg 0, .ldarg 0], locals := [], returnsValue := true } = false := by decide

/-- An `Option` `mapM` relates each output entry to the input entry at the same index. -/
private theorem mapM_entry {α β : Type} {f : α → Option β} :
    ∀ {inputs : List α} {outputs : List β}, inputs.mapM f = some outputs →
      ∀ {index : Nat} {output : β}, outputs[index]? = some output →
        ∃ input, inputs[index]? = some input ∧ f input = some output
  | [], outputs, mapped, index, output, found => by
    simp only [List.mapM_nil, pure, Option.some.injEq] at mapped
    subst mapped
    simp at found
  | input :: inputs, outputs, mapped, index, output, found => by
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at mapped
    obtain ⟨head, headMapped, tail, tailMapped, rfl⟩ := mapped
    cases index with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at found
      subst found
      exact ⟨input, rfl, headMapped⟩
    | succ index => exact mapM_entry tailMapped found
#print axioms mapM_entry

/-- Whether a slot kind is a span slot. -/
private def spanSlot : LocalKind → Bool
  | .span .. => true
  | _ => false

/-- Whether metadata storage is span storage, of primitive or aggregate elements. -/
private def spanStored : StorageType → Bool
  | .span .. | .aggregateSpan .. => true
  | _ => false

/-- Only span storage gives a span slot. -/
private theorem storageKind_span {computed : Array ComputedLayout} {storage : StorageType}
    {kind : LocalKind} (bound : storageKind computed storage = some kind) :
    spanSlot kind = spanStored storage := by
  revert bound
  cases storage <;> (try cases ‹FieldType›) <;>
    simp [storageKind, spanSlot, spanStored, bind, Option.bind_eq_some_iff] <;>
    (intros; subst_vars; first | rfl | (split <;> first | rfl | (rename_i kind; split at kind <;>
      cases kind)))
#print axioms storageKind_span

/-- Native dispatch storage is never span storage, and its types are never spans. -/
private theorem nativeDispatchStorage_span {context : NativeDispatchContext} {type : TypeExpr}
    {localIndex : Option Nat} {pointer : Nat → Bool} {storage : StorageType}
    (stored : nativeDispatchStorage context type localIndex pointer = some storage) :
    spanStored storage = false ∧ spanLocal type = false := by
  revert stored
  cases type <;> simp [nativeDispatchStorage, nativeDispatchInteger, bind, Option.bind_eq_some_iff,
    spanLocal, spanStorage, TypeExpr.spanApplication?, TypeExpr.byteMemoryAccess?] <;>
    (intros; subst_vars; rfl)
#print axioms nativeDispatchStorage_span

/-- A generic instance's storage is span storage exactly for a span type. -/
private theorem typeStorage_apply_span {layouts : List RawLayout} {scope : String} {name : ClassName}
    {element : TypeExpr} {storage : StorageType}
    (stored : typeStorage layouts (.apply (.constructor scope name) element) = some storage) :
    spanStored storage = spanLocal (.apply (.constructor scope name) element) := by
  unfold spanLocal
  cases spanned : spanStorage (.apply (.constructor scope name) element) with
  | none =>
    simp only [typeStorage, typeStorageAt, spanned] at stored
    simp only [Option.isSome_none]
    revert stored
    cases storage <;> simp only [spanStored] <;> (repeat' split) <;> simp
  | some span =>
    have shape : spanStored span = true := by
      revert spanned
      unfold spanStorage
      split
      · simp only [bind, Option.bind_eq_some_iff]
        rintro ⟨_, -, found⟩
        simp only [pure, Option.some.injEq] at found
        subst found
        rfl
      · intro memory
        obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp memory
        rfl
    simp only [typeStorage, typeStorageAt, spanned] at stored
    simp only [Option.isSome_some]
    cases element
    case aggregate identity index =>
      revert stored
      simp only [bind, Option.bind_eq_some_iff]
      rintro ⟨_, -, found⟩
      split at found
      · simp at found
      · simp only [pure, Option.some.injEq] at found
        subst found
        rfl
    all_goals
      simp only [pure, Option.some.injEq] at stored
      subst stored
      exact shape
#print axioms typeStorage_apply_span

/-- Closed metadata storage is span storage exactly for a span type. -/
private theorem typeStorage_span {layouts : List RawLayout} {type : TypeExpr}
    {storage : StorageType} (stored : typeStorage layouts type = some storage) :
    spanStored storage = spanLocal type := by
  cases type
  case apply constructor element =>
    cases constructor
    case constructor scope name => exact typeStorage_apply_span stored
    case objectConstructor scope name =>
      simp only [typeStorage, typeStorageAt] at stored
      split at stored
      · cases stored
        rfl
      · cases stored
    all_goals simp [typeStorage, typeStorageAt] at stored
  case primitive primitive =>
    cases primitive <;>
      simp only [typeStorage, typeStorageAt, PrimitiveType.fieldType?,
        Functor.map, Option.map] at stored <;>
      cases stored <;> rfl
  case pointer element =>
    simp only [spanLocal, spanStorage, TypeExpr.spanApplication?, TypeExpr.byteMemoryAccess?]
    cases element <;> simp only [typeStorage, typeStorageAt] at stored <;>
      (repeat' split at stored) <;> first | (cases stored; rfl) | simp_all [spanStored]
    obtain ⟨_, -, found⟩ := Option.bind_eq_some_iff.mp stored
    split at found <;> cases found <;> rfl
  case spelledModified => simp [typeStorage, typeStorageAt] at stored
  case atom scope name kind =>
    simp only [typeStorage, typeStorageAt] at stored
    split at stored
    · obtain ⟨field, -, rfl⟩ := Option.map_eq_some_iff.mp stored
      rfl
    · split at stored <;> cases stored <;> rfl
  case aggregate identity index =>
    simp only [typeStorage, typeStorageAt] at stored
    obtain ⟨metadata, -, found⟩ := Option.bind_eq_some_iff.mp stored
    split at found
    · cases found
      rfl
    · cases found
  all_goals unfold typeStorage typeStorageAt at stored
  all_goals (try split at stored) <;> cases storage <;>
    simp_all [spanStored, spanLocal, spanStorage, TypeExpr.spanApplication?,
      TypeExpr.byteMemoryAccess?, bind, Option.bind_eq_some_iff]
  all_goals
    (try obtain ⟨_, -, stored⟩ := stored)
    (repeat' split at stored) <;> simp_all
#print axioms typeStorage_span

/-- A local's storage is span storage exactly for a span type, whether native dispatch or the
    metadata type chose it. -/
private theorem orElse_span {native : Option StorageType} {layouts : List RawLayout}
    {type : TypeExpr} {storage : StorageType}
    (nativeSpan : ∀ dispatched, native = some dispatched →
      spanStored dispatched = false ∧ spanLocal type = false)
    (chosen : (native <|> typeStorage layouts type) = some storage) :
    spanStored storage = spanLocal type := by
  cases native with
  | none => exact typeStorage_span chosen
  | some dispatched =>
    obtain ⟨notStored, notSpan⟩ := nativeSpan dispatched rfl
    cases Option.some.inj chosen
    rw [notStored, notSpan]
#print axioms orElse_span

/-- The handler placeholder preserves the span classification of the declared local. -/
private theorem localStorage_span {type : TypeExpr} {storage : StorageType}
    {ordinary : Option StorageType}
    (classify : ordinary = some storage → spanStored storage = spanLocal type)
    (chosen : (if isInterpolationHandler type then some .object else ordinary) = some storage) :
    spanStored storage = spanLocal type := by
  split at chosen
  · rename_i handler
    cases chosen
    rcases Bool.or_eq_true_iff.mp handler with named | named <;> rw [eq_of_beq named] <;> rfl
  · exact classify chosen
#print axioms localStorage_span

/-- The declared local and the slot read by `localAddress` agree on whether it is a span. -/
theorem span_kind_iff_spanLocal {layouts : List RawLayout} {computed : Array ComputedLayout}
    {closed : RawMethod} {raw : RawArguments} {kinds : List LocalKind} {index : Nat}
    {type : TypeExpr} {kind : LocalKind}
    {reachable : List Bool} (arguments : closedArguments layouts closed reachable = some raw)
    (bound : raw.locals.mapM (storageKind computed) = some kinds)
    (declared : closed.locals[index]? = some type) (slot : kinds[index]? = some kind) :
    spanLocal type = (kind matches .span ..) := by
  obtain ⟨storage, stored, kindOf⟩ := mapM_entry bound slot
  rw [closedArguments_eq_list] at arguments
  simp only [closedArgumentsWith, bind, Option.bind_eq_some_iff, pure, Option.some.injEq]
    at arguments
  obtain ⟨parameters, -, locals, localsMapped, code, -, rfl⟩ := arguments
  obtain ⟨⟨declaredType, position⟩, entry, chosen⟩ := mapM_entry localsMapped stored
  rw [List.getElem?_zipIdx, declared] at entry
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at entry
  obtain ⟨rfl, rfl⟩ := entry
  have storedSpan := localStorage_span
    (orElse_span (fun _ dispatched => nativeDispatchStorage_span dispatched)) chosen
  rw [← storedSpan, ← storageKind_span kindOf]
  cases kind <;> rfl
#print axioms span_kind_iff_spanLocal

end Tests.ExtractionParameters
