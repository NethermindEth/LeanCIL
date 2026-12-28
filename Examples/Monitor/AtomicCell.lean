/-!
# Consumer-owned atomic field interpretation

The original CIL passes a symbolic field reference, never a CLR offset. This example interprets
Read and CompareExchange through checked field loads/stores and asserts no CLR correspondence.
-/

namespace AtomicProof
open CIL.Safety CIL.Safety.External CIL.Extraction

/-- The extracted class has one scalar field; its identity comes from the original metadata. -/
def memory : Memory :=
  if Extracted.method0.declared.receiver.isNone then Memory.empty
  else { Memory.empty with
    allocations := fun identity =>
      if identity = 0 then some
        ⟨.object ⟨Extracted.method0Original.receiverClass.getD .void, []⟩,
          ⟨8, 8, []⟩, true, []⟩ else none
    cells := fun _ _ => ⟨0, true⟩
    views := [⟨0, 0, 8, true, true⟩]
    nextIdentity := 1 }

/-- Load only the named field through the ordinary checked field operation. -/
def load (receiver : Reference) (field : FieldRef) (memory : Memory) :
    ExecutionResult CIL.W32 := do
  let (_, [.scalar (.i32 bits)]) ←
    fieldLoad Extracted.method0 field [.object (.address receiver)] memory |
      .error .invalidState
  pure bits

/-- A successful atomic update changes the named field, not arbitrary receiver storage. -/
def store (receiver : Reference) (field : FieldRef) (memory : Memory) (bits : CIL.W32) :
    ExecutionResult Memory := do
  let (next, []) ← fieldStore Extracted.method0 field
    [.scalar (.i32 bits), .object (.address receiver)] memory | .error .invalidState
  pure next

/-- A consumer interpretation of the exact selected atomic reference and its checked arguments. -/
def handler : Handler Nat := fun method arguments memory calls =>
  let interpreted : ExecutionResult (Memory × List Value) := do
    if method.name == name!"Read" then
      let [.field receiver field] := arguments | .error .invalidState
      pure (memory, [.scalar (.i32 (← load receiver field memory))])
    else if method.name == name!"CompareExchange" then
      let [.field receiver field, .value (.scalar (.i32 replacement)),
        .value (.scalar (.i32 expected))] := arguments | .error .invalidState
      let before ← load receiver field memory
      let after ← if before = expected then store receiver field memory replacement
        else pure memory
      pure (after, [.scalar (.i32 before)])
    else .error (.unsupported "Unspecified atomic interpretation")
  match interpreted with
  | .error fault => .raised memory calls fault none
  | .ok (next, values) => .returned next (calls + 1) values

/-- Execute the actual selected method under explicit consumer atomics. -/
def execute (arguments : List Value) : Outcome Nat :=
  External.invoke Extracted.program handler 64 0
    (if Extracted.method0.declared.receiver.isSome then
      .object (.address ⟨0, 0⟩) :: arguments else arguments) memory 0

/-- Observe only a settled normal return and the complete scalar field. -/
def observation : Outcome Nat → Option (List Value × List (BitVec 8) × Nat)
  | .returned memory calls values =>
    some (values, (List.range 4).map (fun offset => (memory.cells 0 offset).bits), calls)
  | _ => none

end AtomicProof
