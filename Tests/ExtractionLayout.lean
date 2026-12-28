import CIL.Extraction.ValueDecoding
import CIL.Resolution

/-! Raw and computed struct layouts and their field uses. -/

open CIL CIL.Extraction

namespace Tests.ExtractionLayout

/-- The sequential leaf and its packed parent whose second field embeds the leaf. -/
def raw : List RawLayout := [
  { identity := "Leaf", explicit := false, packing := 0, declaredSize := -1,
    fields := [⟨.unsigned8, none⟩, ⟨.unsigned32, none⟩] },
  { identity := "Parent", explicit := false, packing := 1, declaredSize := -1,
    fields := [⟨.unsigned8, none⟩, ⟨.aggregate 0, none⟩] }]

def computed : Array ComputedLayout := #[
  ⟨⟨8, [⟨0, 1, false⟩, ⟨4, 4, false⟩]⟩, 4, []⟩,
  ⟨⟨9, [⟨0, 1, false⟩, ⟨1, 8, true⟩]⟩, 1, []⟩]

example : LayoutsValid raw computed := by decide

-- The wrong offset is still in bounds, so the older layout.Valid check accepts it.
def wrong : ComputedLayout := ⟨⟨8, [⟨0, 1, false⟩, ⟨3, 4, false⟩]⟩, 4, []⟩
example : wrong.layout.Valid := by decide
example : validateLayouts raw #[wrong, computed[1]'(by decide)] = false := by decide
example : computeLayouts [{ explicit := false, packing := 0, declaredSize := -1, fields := [⟨.aggregate 0, none⟩] }] = none := by decide
example : computeLayouts [{ explicit := false, packing := 3, declaredSize := -1, fields := [] }] = none := by decide
example : computeLayouts [{ explicit := true, packing := 0, declaredSize := 4, fields := [⟨.unsigned64, some 0⟩] }] = none := by decide
example : computeLayouts [{ explicit := false, packing := 0, declaredSize := -1, fields := [] }] =
    some #[⟨⟨1, []⟩, 1, []⟩] := by decide
-- Declared size is not rounded to alignment; nested alignment remains independent of size.
example : computeLayouts [{ explicit := false, packing := 0, declaredSize := 9,
                            fields := [⟨.unsigned64, none⟩] }] =
    some #[⟨⟨9, [⟨0, 8, false⟩]⟩, 8, []⟩] := by decide
-- Auto layout is sequential only for equal-width primitive fields: CoreCLR reorders mixed widths.
example : computeLayouts [{ explicit := false, auto := true, packing := -1, declaredSize := -1,
                            fields := [⟨.unsigned64, none⟩, ⟨.unsigned64, none⟩] }] =
    some #[⟨⟨16, [⟨0, 8, false⟩, ⟨8, 8, false⟩]⟩, 8, []⟩] := by decide
example : computeLayouts [{ explicit := false, auto := true, packing := -1, declaredSize := -1, fields := [⟨.unsigned32, none⟩, ⟨.unsigned64, none⟩] }] = none := by decide
example : computeLayouts [{ explicit := false, auto := true, packing := -1, declaredSize := -1, fields := [⟨.unsigned64, some 0⟩, ⟨.unsigned64, none⟩] }] = none := by decide
example : computeLayouts [{ explicit := false, auto := true, packing := 4, declaredSize := -1, fields := [⟨.unsigned64, none⟩, ⟨.unsigned64, none⟩] }] = none := by decide
example : computeLayouts [{ explicit := false, auto := true, packing := -1, declaredSize := 32, fields := [⟨.unsigned64, none⟩, ⟨.unsigned64, none⟩] }] = none := by decide
example : computeLayouts [{ explicit := true, auto := true, packing := -1, declaredSize := 16, fields := [⟨.unsigned64, some 0⟩, ⟨.unsigned64, some 8⟩] }] = none := by decide
example : computeLayouts [{ explicit := false, auto := true, packing := -1, declaredSize := -1, fields := [] }] = none := by decide
example : computeLayouts [{ explicit := false, packing := 0, declaredSize := -1, fields := [⟨.unsigned64, none⟩] },
  { explicit := false, auto := true, packing := -1, declaredSize := -1, fields := [⟨.aggregate 0, none⟩, ⟨.aggregate 0, none⟩] }] = none := by decide
-- A field of an auto-layout struct aligns to its instance size capped at 8, not to its widest field:
-- `struct { byte; (byte, byte, byte); byte; (byte, byte); byte }` places the tuples at 4 and 10 in 16 bytes.
example : computeLayouts [
    { explicit := false, auto := true, packing := -1, declaredSize := -1,
      fields := [⟨.unsigned8, none⟩, ⟨.unsigned8, none⟩, ⟨.unsigned8, none⟩] },
    { explicit := false, auto := true, packing := -1, declaredSize := -1,
      fields := [⟨.unsigned8, none⟩, ⟨.unsigned8, none⟩] },
    { explicit := false, packing := 0, declaredSize := -1,
      fields := [⟨.unsigned8, none⟩, ⟨.aggregate 0, none⟩, ⟨.unsigned8, none⟩, ⟨.aggregate 1, none⟩,
        ⟨.unsigned8, none⟩] }] =
  some #[⟨⟨4, [⟨0, 1, false⟩, ⟨1, 1, false⟩, ⟨2, 1, false⟩]⟩, 4, []⟩,
    ⟨⟨2, [⟨0, 1, false⟩, ⟨1, 1, false⟩]⟩, 2, []⟩,
    ⟨⟨16, [⟨0, 1, false⟩, ⟨4, 4, true⟩, ⟨8, 1, false⟩, ⟨10, 2, true⟩, ⟨12, 1, false⟩]⟩, 4, []⟩] := by
  decide

/-- An `[InlineArray(20)]` struct of bytes and one of 4 words, each sized from its metadata repeat
    count and element rather than from an extractor-supplied size. -/
def inlineBytes : RawLayout :=
  { identity := "Bytes20", explicit := false, packing := 0, declaredSize := 0,
    inlineLength := some 20, fields := [⟨.unsigned8, none⟩] }
def inlineWords : RawLayout :=
  { identity := "Words4", explicit := false, packing := 0, declaredSize := 0,
    inlineLength := some 4, fields := [⟨.unsigned64, none⟩] }

example : LayoutsValid [inlineBytes, inlineWords]
  #[⟨⟨20, [⟨0, 1, false⟩]⟩, 1, []⟩, ⟨⟨32, [⟨0, 8, false⟩]⟩, 8, []⟩] := by decide
-- A size from the wrong repeat count or the wrong element width does not validate.
example : ¬ LayoutsValid [inlineBytes] #[⟨⟨19, [⟨0, 1, false⟩]⟩, 1, []⟩] := by decide
example : ¬ LayoutsValid [inlineWords] #[⟨⟨16, [⟨0, 8, false⟩]⟩, 8, []⟩] := by decide
def inlineHalfWords : RawLayout := { inlineWords with fields := [⟨.unsigned32, none⟩] }
example : ¬ LayoutsValid [inlineHalfWords] #[⟨⟨32, [⟨0, 4, false⟩]⟩, 4, []⟩] := by decide
-- CoreCLR rejects a zero count, a second field, an explicit layout and a declared size.
example : computeLayouts [{ inlineBytes with inlineLength := some 0 }] = none := by decide
example :
    computeLayouts [{ inlineBytes with fields := [⟨.unsigned8, none⟩, ⟨.unsigned8, none⟩] }] =
      none := by decide
def inlineExplicit : RawLayout :=
  { inlineBytes with explicit := true, declaredSize := 20, fields := [⟨.unsigned8, some 0⟩] }
example : computeLayouts [inlineExplicit] = none := by decide
example : computeLayouts [{ inlineBytes with declaredSize := 20 }] = none := by decide

/-- An `[InlineArray(2)]` ref struct whose one field is a read-only byte span. -/
def inlineSpans : RawLayout :=
  { identity := "Spans2", explicit := false, packing := 0, declaredSize := 0,
    byRefLike := true, inlineLength := some 2, fields := [⟨.span 1 false, none⟩] }

-- One span has one reserved slot. A repeated span has no layout, whatever its owner's use.
example : computeLayouts [{ inlineSpans with inlineLength := some 1 }] =
  some #[⟨⟨16, [⟨0, 16, false⟩]⟩, 8, [⟨0, 1, false⟩]⟩] := by decide
example : computeLayouts [inlineSpans] = none := by decide

/-- The second field of Leaf holds an unsigned word at byte four. -/
private def leafWord : FieldRef :=
  { owner := .aggregate "Leaf" 0, index := 1, name := name!"word",
    type := .primitive .uint32 }

/-- The decoded load and its execution environment share the typed field operand. -/
theorem leaf_word_shape :
    let site : RawInstruction := ⟨0, 0x7b,
      .field leafWord.owner leafWord.index leafWord.type leafWord.name false⟩
    let environment : LayoutEnvironment := { rawLayouts := raw, layouts := computed }
    Instruction.ofRaw? none site = some (.ldfld leafWord) ∧
      environment.fieldShape leafWord = .value 4 4 false := ⟨rfl, by decide +kernel⟩
#print axioms leaf_word_shape

/-- Layout validation rejects the in-bounds offset three. A correct layout also refuses a
    field operand that names the parent with the leaf's row or holds the parent's nested field. -/
theorem leaf_word_forgeries :
    let environment : LayoutEnvironment := { rawLayouts := raw, layouts := computed }
    ¬ LayoutsValid raw (computed.set! 0 wrong) .x64 ∧
      environment.fieldShape { leafWord with owner := .aggregate "Parent" 0 } =
        .unsupported "Field owner is not a value type" ∧
      environment.fieldShape { leafWord with owner := .aggregate "Parent" 1 } =
        .unsupported "Field outside the checked layouts" := by decide +kernel
#print axioms leaf_word_forgeries

/-- Raw layout rows naming runtime span or vector instances are refused. -/
theorem rejects_modeled_external_layouts :
    let row (identity : String) : RawLayout := {
      identity, explicit := false, packing := 0, declaredSize := 0,
      fields := [{ type := .signed32 }] }
    let vectorScope := "System.Runtime.Intrinsics, Version=11.0.0.0, Culture=neutral, " ++
      "PublicKeyToken=cc7b13ffcd2ddd51"
    (computeLayouts [row (runtimeScope ++ "::System.Span`1<System.Int32>")]).isNone ∧
    (computeLayouts [row (runtimeScope ++ "::System.ReadOnlySpan`1<System.Int32>")]).isNone ∧
    (computeLayouts [row (vectorScope ++
      "::System.Runtime.Intrinsics.Vector128`1<System.UInt64>")]).isNone ∧
    (computeLayouts [row (vectorScope ++
      "::System.Runtime.Intrinsics.Vector256`1<System.UInt64>")]).isNone ∧
    (computeLayouts [row (vectorScope ++
      "::System.Runtime.Intrinsics.Vector512`1<System.UInt64>")]).isNone ∧
    (computeLayouts [row "Fixture::UserBox`1<System.Int32>"]).isSome := by decide +kernel
#print axioms rejects_modeled_external_layouts

end Tests.ExtractionLayout
