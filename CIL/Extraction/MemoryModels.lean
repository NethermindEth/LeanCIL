import CIL.Extraction.SpanModels

/-!
# Byte memories

`Memory<byte>` and `ReadOnlyMemory<byte>` are stored as the byte view their `Span` gives, so each
member is the span operation it agrees with: `Span` keeps the view, `Length`, `IsEmpty` and `Slice`
are the span members, and construction is the array view of the same bounds. Only an array or
`Empty` builds a memory here; a string or `MemoryManager<T>` backing has no model.
-/

namespace CIL.Extraction

/-- Signature spelling of the two runtime memory definitions. -/
private def memoryName (writable : Bool) : String :=
  if writable then "System.Memory`1" else "System.ReadOnlyMemory`1"

/-- The generic definition of a writable or read-only memory. -/
def memoryHead (writable : Bool) : TypeExpr :=
  .constructor runtimeScope (memoryName writable)

/-- The only element a modelled memory holds. -/
private def byteElement : TypeExpr := .primitive .byte

/-- The members of an existing memory, the two static members and the writable conversion. -/
private inductive MemoryMember where
  | span | length | isEmpty | slice (counted : Bool) | empty | array | readOnly

/-- The member name used to index calls in the model table. -/
private def MemoryMember.name : MemoryMember → MetadataName
  | .span => name!"get_Span"
  | .length => name!"get_Length"
  | .isEmpty => name!"get_IsEmpty"
  | .slice _ => name!"Slice"
  | .empty => name!"get_Empty"
  | .array | .readOnly => name!"op_Implicit"

/-- The member's signature over `element`: the owner variable when open, the element when
    closed. -/
private def MemoryMember.signature (member : MemoryMember) (writable : Bool)
    (element : TypeExpr) : OpenSignature :=
  let owner := TypeExpr.apply (memoryHead writable) element
  let int := TypeExpr.primitive .int32
  match member with
  | .span => ⟨0x20, .apply (spanHead writable) element, []⟩
  | .length => ⟨0x20, int, []⟩
  | .isEmpty => ⟨0x20, .primitive .boolean, []⟩
  | .slice counted => ⟨0x20, owner, if counted then [int, int] else [int]⟩
  | .empty => ⟨0, owner, []⟩
  | .array => ⟨0, owner, [.array element]⟩
  | .readOnly => ⟨0, .apply (memoryHead false) element, [owner]⟩

/-- The declaration and exact external target of a memory member. -/
private def MemoryMember.operand (member : MemoryMember) (writable : Bool) : ModelOperand :=
  let memberName := match member with
    | .span => "get_Span" | .length => "get_Length" | .isEmpty => "get_IsEmpty"
    | .slice _ => "Slice" | .empty => "get_Empty" | .array | .readOnly => "op_Implicit"
  .external (fun _ => member.signature writable (.ownerParameter 0)) memberName fun method => do
    let .apply _ element := method.owner | none
    let name ← spanElementName element
    let owner := memoryName writable
    let span := if writable then "System.Span`1" else "System.ReadOnlySpan`1"
    let (result, parameters) := match member with
      | .span => (span ++ "<!0>", "")
      | .length => ("System.Int32", "")
      | .isEmpty => ("System.Boolean", "")
      | .slice counted => (owner ++ "<!0>", if counted then "System.Int32,System.Int32"
          else "System.Int32")
      | .empty => (owner ++ "<!0>", "")
      | .array => (owner ++ "<!0>", "!0[]")
      | .readOnly => ("System.ReadOnlyMemory`1<!0>", "System.Memory`1<!0>")
    return s!"{runtimeScope}::{result} {owner}<{name}>::{memberName}({parameters})"

/-- A closed byte memory, this member's name and its closed signature select the overload. -/
private def MemoryMember.accepts (member : MemoryMember) (writable : Bool) (method : MethodRef) :
    Bool := match method.owner with
  | .apply head element =>
    head == memoryHead writable && (element matches .primitive .byte) &&
      method.name == member.name && method.genericArity == 0 && method.methodArguments.isEmpty &&
      method.signature (if method.hasThis then 0x20 else 0) == member.signature writable element
  | _ => false

/-- The span operation the member agrees with on the memory's view. A writable `Span` keeps the
    view unchanged: reinterpreting bytes as bytes preserves its reference, length and access. -/
private def MemoryMember.operation (member : MemoryMember) (writable : Bool)
    (reader : CallLayouts) (method : MethodRef) : Option MemoryOp := do
  let _ ← reader.storage method.owner
  match member with
  | .span => return if writable then .spanReinterpret 1 1 true else .spanReadOnly
  | .length => return .spanLength
  | .isEmpty => return .observeView .spanEmpty
  | .slice counted => return .spanSlice counted
  | .empty => return .spanEmpty 1 writable
  | .readOnly => return .spanReadOnly
  | .array =>
    let _ ← reader.storage (.array byteElement)
    return .arraySpan .unsigned8 writable .whole

/-- A memory overload binds its own declaration and produces only memory models. -/
private def MemoryMember.overload (member : MemoryMember) (writable : Bool) : ModelOverload :=
  { operand := member.operand writable, accepts := member.accepts writable,
    resolve := fun reader method =>
      RuntimeModel.memory <$> member.operation writable reader method }

/-- All overloads of one memory member share its reserved table slot. -/
private def memoryEntry (writable : Bool) (member : MemoryMember)
    (others : List MemoryMember := []) : ModelEntry :=
  { opcode := .call, owner := memoryHead writable, name := member.name, ownsName := true,
    overloads := (member :: others).map (·.overload writable) }

/-- The conversions besides the array one: only a writable memory converts to a read-only one. -/
private def arrayConversions : Bool → List MemoryMember
  | true => [.readOnly]
  | false => []

/-- Both memory owners convert an array. Each entry is a plain `memoryEntry` application, so the
    literal table keeps the cells `runtimeModels_entries` looks up. -/
def memoryEntries : List ModelEntry := [true, false].flatMap fun writable =>
  [memoryEntry writable .array (arrayConversions writable),
   memoryEntry writable (.slice false) [.slice true],
   memoryEntry writable .span, memoryEntry writable .length,
   memoryEntry writable .isEmpty, memoryEntry writable .empty]

/-- Every resolved memory member executes a checked memory operation. -/
theorem memoryEntries_yields {property : RuntimeModel → Prop}
    (memory : ∀ operation, property (.memory operation)) :
    ∀ entry ∈ memoryEntries, entry.Yields property := by
  have yields (writable : Bool) (member : MemoryMember) (others : List MemoryMember) :
      (memoryEntry writable member others).Yields property := by
    intro reader method model found
    obtain ⟨row, selected, resolved⟩ := Option.bind_eq_some_iff.mp found
    have listed := ModelEntry.select?_mem (entry := memoryEntry writable member others) selected
    obtain ⟨form, _, rfl⟩ := List.mem_map.mp listed
    obtain ⟨operation, _, rfl⟩ := Option.map_eq_some_iff.mp resolved
    exact memory operation
  intro entry member
  simp only [memoryEntries, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at member
  obtain ⟨writable, _, rfl | rfl | rfl | rfl | rfl | rfl⟩ := member <;> apply yields

#print axioms memoryEntries_yields

/-- The array or counted constructor's parameters over `element`. -/
private def constructorSignature (counted : Bool) (element : TypeExpr) : OpenSignature :=
  let int := TypeExpr.primitive .int32
  ⟨0x20, .void, .array element :: if counted then [int, int] else []⟩

/-- The constructor's exact external target over the closed byte owner. -/
private def constructorOperand (writable counted : Bool) : ModelOperand :=
  .external (fun _ => constructorSignature counted (.ownerParameter 0)) ".ctor" fun method => do
    let .apply _ element := method.owner | none
    let name ← spanElementName element
    let parameters := if counted then "!0[],System.Int32,System.Int32" else "!0[]"
    return s!"{runtimeScope}::System.Void {memoryName writable}<{name}>::.ctor({parameters})"

/-- A constructor builds the array view of the same bounds. -/
private def memoryConstructor (writable counted : Bool) (reader : CallLayouts)
    (method : MethodRef) : Option SpanConstructor := do
  let _ ← reader.storage method.owner
  let _ ← reader.storage (.array byteElement)
  return .array .unsigned8 writable (if counted then .counted else .whole)

/-- The closed constructor must agree with the declaration; `model` says what the opcode does
    with the constructed memory. -/
private def constructorOverload (writable : Bool) (model : SpanConstructor → RuntimeModel)
    (counted : Bool) : ModelOverload :=
  { operand := constructorOperand writable counted
    accepts := fun method => match method.owner with
      | .apply head element => head == memoryHead writable && (element matches .primitive .byte) &&
          method.name == name!".ctor" && method.hasThis && method.genericArity == 0 &&
          method.methodArguments.isEmpty &&
          method.signature 0x20 == constructorSignature counted element
      | _ => false
    resolve := fun reader method => model <$> memoryConstructor writable counted reader method }

/-- Both memory owners reserve their constructor name under `newobj` and under `call`. -/
def memoryConstructorEntries : List ModelEntry := [true, false].flatMap fun writable =>
  [{ opcode := .newobj, owner := memoryHead writable, name := name!".ctor", ownsName := true,
     overloads := [false, true].map (constructorOverload writable fun constructor =>
       .memory constructor.operation) },
   { opcode := .call, owner := memoryHead writable, name := name!".ctor", ownsName := true,
     overloads := [false, true].map (constructorOverload writable .spanInPlace) }]

/-- A resolved memory constructor executes its checked memory operation, or runs in place. -/
theorem memoryConstructorEntries_yields {property : RuntimeModel → Prop}
    (memory : ∀ operation, property (.memory operation))
    (inPlace : ∀ constructor, property (.spanInPlace constructor)) :
    ∀ entry ∈ memoryConstructorEntries, entry.Yields property := by
  intro entry member reader method model found
  obtain ⟨writable, _, member⟩ := List.mem_flatMap.mp member
  obtain ⟨row, selected, resolved⟩ := Option.bind_eq_some_iff.mp found
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  all_goals
    obtain ⟨counted, _, rfl⟩ := List.mem_map.mp (ModelEntry.select?_mem selected)
    obtain ⟨constructor, _, rfl⟩ := Option.map_eq_some_iff.mp resolved
  · exact memory _
  · exact inPlace constructor

#print axioms memoryConstructorEntries_yields

/-- The array overloads of `MemoryExtensions.AsMemory` belong to System.Memory. -/
private def extensionOwner : TypeExpr := .atom spanMemoryScope "System.MemoryExtensions" .classType

/-- The number of int32 parameters determines which part of the array the memory covers. -/
private def extensionSignature (range : ArraySpanRange) (element : TypeExpr) : OpenSignature :=
  let bounds := List.replicate (range.argumentCount - 1) (.primitive .int32)
  ⟨0x10, .apply (memoryHead true) element, .array element :: bounds⟩

/-- The external identity retains the method type variable from the original MemberRef. -/
private def extensionOperand (range : ArraySpanRange) : ModelOperand :=
  let parameters := ",".intercalate ("!!0[]" :: List.replicate (range.argumentCount - 1)
    "System.Int32")
  let target := s!"{spanMemoryScope}::System.Memory`1<!!0> System.MemoryExtensions::AsMemory"
  .external (fun _ => extensionSignature range (.parameter 0)) "AsMemory"
    (fun _ => s!"{target}({parameters})")

/-- `AsMemory` builds the writable array view of the same bounds. -/
private def extensionOperation (range : ArraySpanRange) (reader : CallLayouts) :
    Option MemoryOp := do
  let _ ← reader.storage (.array byteElement)
  return .arraySpan .unsigned8 true range

/-- Only `AsMemory<byte>` with this closed array signature selects the overload. -/
private def extensionOverload (range : ArraySpanRange) : ModelOverload :=
  { operand := extensionOperand range
    accepts := fun method => match method.methodArguments with
      | [element] => !method.hasThis && method.genericArity == 1 &&
          method.owner == extensionOwner && (element matches .primitive .byte) &&
          method.name == name!"AsMemory" &&
          method.signature 0x10 == extensionSignature range element
      | _ => false
    resolve := fun reader _ => RuntimeModel.memory <$> extensionOperation range reader }

/-- The reserved member admits the whole-array, start-index and counted overloads. -/
def asMemoryEntries : List ModelEntry :=
  [{ opcode := .call, owner := extensionOwner, name := name!"AsMemory", ownsName := true,
     overloads := [.whole, .fromStart, .counted].map extensionOverload }]

/-- Each selected array overload executes a checked memory operation. -/
theorem asMemoryEntries_yields {property : RuntimeModel → Prop}
    (memory : ∀ op, property (.memory op)) :
    ∀ entry ∈ asMemoryEntries, entry.Yields property := by
  intro entry member reader method model found
  simp only [asMemoryEntries, List.mem_singleton] at member
  subst entry
  obtain ⟨row, selected, resolved⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨range, _, rfl⟩ := List.mem_map.mp (ModelEntry.select?_mem selected)
  change Option.map RuntimeModel.memory (extensionOperation range reader) = some model at resolved
  obtain ⟨op, _, rfl⟩ := Option.map_eq_some_iff.mp resolved
  exact memory op

#print axioms asMemoryEntries_yields

end CIL.Extraction
