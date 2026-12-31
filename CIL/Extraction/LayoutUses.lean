import CIL.Extraction.Layout
import CIL.Instructions

/-!
# Layout uses

A `LayoutUse` names a struct construction, local or parameter home. `MethodLayoutsValid`
checks its size and the reserved span field against the computed layout. Instance field
instructions carry a typed field reference and read their offset and width from that layout.
`LayoutUsesComplete` derives the required uses from the raw method.
-/

namespace CIL.Extraction

attribute [local instance high] conditionDecidable

/-- The native-width negative stride used to subtract an element offset. -/
def subtractionStride (width : Nat) : Nat := (-(BitVec.ofNat 64 width)).toNat

/-- Scaling by the negative stride is exactly native-width subtraction of the scaled offset. -/
theorem subtractionStride_mul (width : Nat) (offset : BitVec 64) :
    BitVec.ofNat 64 (subtractionStride width) * offset = -(BitVec.ofNat 64 width * offset) := by
  simp only [subtractionStride, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.neg_mul]
#print axioms subtractionStride_mul

/-- Whether a load of a field of this kind sign-extends it to the evaluation stack: only the
    narrow signed integers do. -/
def signedField (kind : FieldType) : Bool := kind == .signed8 || kind == .signed16

/-- The site and raw layout index of a struct construction or frame slot. -/
inductive LayoutUse where
  /-- A managed construction's link states the size and any span field of its temporary. -/
  | size (pc type : Nat)
  | local (slot type : Nat)
  | parameter (slot type : Nat)
  deriving DecidableEq, Repr

/-- A local with several span fields can only be used through its address. -/
def localStaysInPlace (code : List Instruction) (slot : Nat) : Bool :=
  code.all fun instruction => match instruction with
    | .ldloc index | .stloc index => index != slot
    | _ => true

/-- Bind independently computed layout data to actual instructions and frame slots. -/
def validateLayoutUse (raw : List RawLayout) (layouts : Array ComputedLayout)
    (method : Method) : LayoutUse → Bool
  | .size pc type => (do
      let _ ← raw[type]?
      let layout ← layouts[type]?
      let operation ← method.code[pc]?
      -- A construction allocates the size its link states; its operand states none.
      return operation.constructs && match method.linkAt pc with
        | some (.aggregate _ width) => width.val == layout.layout.size && layout.spans.isEmpty
        | some (.holder _ width field) =>
          width.val == layout.layout.size && layout.spans == [field]
        | none => layout.spans.isEmpty
        | _ => false).getD false
  | .local slot type => (do
      let layout ← layouts[type]?
      match ← method.localKinds[slot]? with
      | .aggregate size => return size.val == layout.layout.size && layout.spans.isEmpty
      | .structWithSpans size spans =>
        return size.val == layout.layout.size && spans == layout.spans &&
          (spans.length == 1 || localStaysInPlace method.code slot)
      | _ => return false).getD false
  | .parameter slot type => (do
      let layout ← layouts[type]?
      match (← method.parameterHomes[slot]?).2 with
      | .aggregate size => return size.val == layout.layout.size && layout.spans.isEmpty
      | .structWithSpans size [field] =>
        let metadata ← raw[type]?
        return metadata.inlineLength.getD 1 == 1 && size.val == layout.layout.size &&
          layout.spans == [field]
      | _ => return false).getD false

/-- The layout table is valid for the method's architecture and every listed use agrees
    with it. -/
def MethodLayoutsValid (raw : List RawLayout) (layouts : Array ComputedLayout)
    (method : Method) (uses : List LayoutUse) : Prop :=
  LayoutsValid raw layouts method.profile.architecture ∧
    ∀ use ∈ uses, validateLayoutUse raw layouts method use = true

instance (raw : List RawLayout) (layouts : Array ComputedLayout) (method : Method)
    (uses : List LayoutUse) : Decidable (MethodLayoutsValid raw layouts method uses) :=
  inferInstanceAs (Decidable (_ ∧ _))

end CIL.Extraction
