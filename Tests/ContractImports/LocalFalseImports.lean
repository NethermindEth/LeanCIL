import CIL.Instructions

/-! A premise named like the generated `Extracted.ImportsHold` that no program meets, declared by
    the proof author for an extraction that has no imports. -/

def Extracted.ImportsHold (_ : CIL.Program) : Prop := False
