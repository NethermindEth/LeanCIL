import CIL.Safety.MethodContract

namespace SpanImportFixture
open CIL.Safety

/-- `Copy(source, target)` over byte spans at `from` and `to`: writes the source bytes to the target. -/
def copy : MethodContract (SpanView × SpanView × Reference × Reference × List (BitVec 8)) Unit where
  args := fun (source, target, _, _, _) => [.bufferSpan source, .bufferSpan target]
  results _ := []
  pre := fun (source, target, origin, destination, bytes) memory => memory.WellFormed ∧
    source.validate memory = .ok () ∧ source.width = 1 ∧ source.writable = false ∧
    source.reference = .address origin ∧ source.length = bytes.length ∧
    read memory origin bytes.length 1 = .ok bytes ∧ target.validate memory = .ok () ∧ target.width = 1 ∧
    target.writable = true ∧ target.reference = .address destination ∧ bytes.length ≤ target.length ∧
    access memory destination bytes.length 1 true = .ok ()
  footprint := fun (_, _, _, destination, bytes) => [(destination, bytes.length)]
  post := fun (_, _, _, destination, bytes) _ final _ => read final destination bytes.length 1 = .ok bytes

end SpanImportFixture
