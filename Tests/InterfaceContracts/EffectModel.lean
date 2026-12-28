/-! Consumer interpretations of the same interface members used by the summary fixture. -/

namespace InterfaceFixture.EffectModel
open CIL.Safety CIL.Safety.External CIL.Extraction

/-- The opaque receiver's identity is taken from the unchanged caller's metadata. -/
def receiverType : TypeExpr := Extracted.method0Original.parameters[0]?.getD .void

/-- One live opaque interface receiver; its implementation is deliberately not extracted. -/
def memory : Memory :=
  { Memory.empty with
    allocations := fun identity =>
      if identity = 0 then some ⟨.object ⟨receiverType, []⟩, ⟨8, 8, []⟩, true, []⟩ else none
    nextIdentity := 1 }

/-- Interpret the getters, counting actual calls without asserting implementation correspondence. -/
def reads : Handler Nat := fun method arguments memory calls =>
  match arguments with
  | [.value (.object (.address _))] =>
    if method.name == name!"get_IsEnabled" then
      .returned memory (calls + 1) [.scalar (.i32 1)]
    else if method.name == name!"get_MaxSize" then
      .returned memory (calls + 1) [.scalar (.i32 17)]
    else .raised memory calls (.unsupported "Unselected interface model") none
  | _ => .raised memory calls .invalidState none

/-- The first call can remain pending; later attempts complete through the same interpretation. -/
def waits : Handler Nat := fun method arguments memory calls =>
  if calls = 0 then .blocked memory 1 else reads method arguments memory calls

/-- Execute the selected caller, optionally in a program extended with import implementations. -/
def execute (program : CIL.Program) : Outcome Nat :=
  External.invoke program reads 32 0 [.object (.address ⟨0, 0⟩)] memory 0

end InterfaceFixture.EffectModel
