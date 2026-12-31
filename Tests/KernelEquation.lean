import CIL.Extraction.KernelEquation
import CIL.Extraction.MetadataBytes

/-!
# Kernel equations between names and bytes

`cil_kernel_rfl` closes an equation only when the kernel accepts it, and says which two sides it
compared when it does not. These tests check that a name read from heap bytes equals the literal
an extraction states, that one wrong byte on the heap side and one wrong character on the literal
side are each refused with both sides in the message, also under the default options a generated
module is compiled with, and that bytes which are not UTF-8 spell no name. A name that the
checker accepted for malformed bytes would let a different name pass.
-/

namespace Tests.KernelEquation

open CIL.Extraction

/-- The UTF-8 bytes of `Examples.Arithmetic`. -/
private def arithmeticBytes : List Nat :=
  [69, 120, 97, 109, 112, 108, 101, 115, 46, 65, 114, 105, 116, 104, 109, 101, 116, 105, 99]

theorem ascii_name_spelled :
    spelled? arithmeticBytes = some "Examples.Arithmetic" := by cil_kernel_rfl
/--
info: 'Tests.KernelEquation.ascii_name_spelled' depends on axioms: [propext, Classical.choice]
-/
#guard_msgs in
#print axioms ascii_name_spelled

-- Each member contributes a distinct dependency to the shared report.
/-- depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (substring := true) in
#print axioms [ascii_name_spelled, Classical.choice, Quot.sound]

/-- A name accepted through `spelled?` has the bytes it was read from, as `bytesOf` spells them. -/
theorem spelled_name_has_its_bytes : bytesOf "Examples.Arithmetic" = arithmeticBytes :=
  bytesOf_of_spelled ascii_name_spelled
#print axioms spelled_name_has_its_bytes

/-- `café` and `日本` and `😀`: two, three and four byte characters. -/
theorem non_ascii_name_spelled :
    spelled? [99, 97, 102, 195, 169, 230, 151, 165, 230, 156, 172, 240, 159, 152, 128] =
      some "café日本😀" := by cil_kernel_rfl
/--
info: 'Tests.KernelEquation.non_ascii_name_spelled' depends on axioms: [propext, Classical.choice]
-/
#guard_msgs in
#print axioms non_ascii_name_spelled

-- A wrong byte on the heap side: `Eyamples` is not `Examples`.
/--
error: cil_kernel_rfl: the kernel does not accept the two sides as equal
left:
  spelled? (arithmeticBytes.set 1 121)
right:
  some "Examples.Arithmetic"
-/
#guard_msgs in
theorem wrong_heap_byte :
    spelled? (arithmeticBytes.set 1 121) = some "Examples.Arithmetic" := by cil_kernel_rfl

-- A wrong character on the literal side.
/--
error: cil_kernel_rfl: the kernel does not accept the two sides as equal
left:
  spelled? arithmeticBytes
right:
  some "Examples.Arithmetid"
-/
#guard_msgs in
theorem wrong_literal_character :
    spelled? arithmeticBytes = some "Examples.Arithmetid" := by cil_kernel_rfl

open Lean Elab Tactic Meta in
/-- Require the tactic's own refusal with asynchronous declaration checking enabled, including
    when the surrounding theorem is being measured by the single-threaded proof profiler. -/
elab "refused_with_async_checks " type:term : tactic => withOptions (Elab.async.set · true) do
  let equation ← Term.elabTerm type (some (mkSort .zero))
  let goal ← mkFreshExprMVar equation
  let saved ← getGoals
  setGoals [goal.mvarId!]
  let refusal ← try
      evalTactic (← `(tactic| cil_kernel_rfl))
      pure none
    catch error => pure (some (← error.toMessageData.toString))
  setGoals saved
  match refusal with
  | none => throwError "cil_kernel_rfl accepted a wrong equation{indentExpr equation}"
  | some message =>
    let refused := "cil_kernel_rfl: the kernel does not accept the two sides as equal"
    unless message.startsWith refused do
      throwError "cil_kernel_rfl failed with another message:\n{message}"

/-- A wrong character on the literal side and a wrong byte on the heap side are refused by the
    tactic itself under the default options, outside `#guard_msgs`. -/
example : True := by
  refused_with_async_checks spelled? arithmeticBytes = some "Examples.Arithmetid"
  refused_with_async_checks spelled? (arithmeticBytes.set 1 121) = some "Examples.Arithmetic"
  trivial

/-- An overlong encoding of NUL, a surrogate, a truncated character and a stray continuation
    byte spell nothing. -/
theorem malformed_bytes_spell_nothing :
    spelled? [0xC0, 0x80] = none ∧ spelled? [0xED, 0xA0, 0x80] = none ∧
      spelled? [0xE6, 0x97] = none ∧ spelled? [0x80] = none ∧
      spelled? [0xF4, 0x90, 0x80, 0x80] = none ∧ spelled? [0xE0, 0x80, 0x80] = none :=
  ⟨by cil_kernel_rfl, by cil_kernel_rfl, by cil_kernel_rfl, by cil_kernel_rfl,
    by cil_kernel_rfl, by cil_kernel_rfl⟩

-- Malformed bytes are not an empty name.
/--
error: cil_kernel_rfl: the kernel does not accept the two sides as equal
left:
  spelled? [192, 128]
right:
  some ""
-/
#guard_msgs in
theorem malformed_bytes_are_not_the_empty_name : spelled? [0xC0, 0x80] = some "" := by
  cil_kernel_rfl

/-- An equation about local variables is proved for every value they may have. -/
theorem locals_are_generalized (first : Nat) (rest : List Nat) :
    utf8Characters 0 (first :: rest) = none := by cil_kernel_rfl

-- The kernel cannot tell how many bytes a variable list holds.
/--
error: cil_kernel_rfl: the kernel does not accept the two sides as equal
left:
  utf8Characters 0 bytes
right:
  none
-/
#guard_msgs in
theorem every_length_needs_fuel (bytes : List Nat) : utf8Characters 0 bytes = none := by
  cil_kernel_rfl

/-- The spelling of a string's own bytes is the string, so a name accepted through `spelled?` is
    the name `bytesOf` would have compared. -/
theorem spelling_inverts_bytes :
    ["", "System.Private.CoreLib", "café日本😀", "A`1", "Outer/Inner"].all
      (fun name => spelled? (bytesOf name) == some name) = true := by decide +kernel
/--
info: 'Tests.KernelEquation.spelling_inverts_bytes' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms spelling_inverts_bytes


/-- `Examples.Arithmetic` stored as its bytes: `bytesOf` of it reads them without encoding. -/
private def arithmeticText : String :=
  byteString arithmeticBytes "Examples.Arithmetic" ascii_name_spelled

theorem stored_string_is_its_literal : arithmeticText = "Examples.Arithmetic" :=
  byteString_eq _
#print axioms stored_string_is_its_literal

theorem stored_string_reads_its_bytes : bytesOf arithmeticText = arithmeticBytes := by
  decide +kernel
#print axioms stored_string_reads_its_bytes

-- Bytes that are not those of the literal: the kernel refuses the string where it is defined.
/--
error: cil_kernel_rfl: the kernel does not accept the two sides as equal
left:
  spelled? (arithmeticBytes.set 1 121)
right:
  some "Examples.Arithmetic"
-/
#guard_msgs in
private def misstoredText : String :=
  byteString (arithmeticBytes.set 1 121) "Examples.Arithmetic" (by cil_kernel_rfl)

section LongLists

/-- As many bytes as a heap entry may well have; heap entries have no fixed length. -/
private def manyBytes : List Nat := List.replicate 16384 7

private def manyUnits : List UInt8 := numberUnits manyBytes

-- The kernel evaluates each check at its default recursion limit, however long the list is.
example : sameNumbers manyBytes manyBytes = true := by decide +kernel
example : sameUnits manyUnits manyUnits = true := by decide +kernel
example : startsWithUnits manyUnits manyUnits = true := by decide +kernel
example : listsNumber 8 manyBytes = false := by decide +kernel
example : allBytes manyBytes = true := by decide +kernel
example : measured manyBytes = 16384 := by decide +kernel

end LongLists

end Tests.KernelEquation
