import CIL.Instructions

/-!
# Code suffixes

`cil_instruction_equations` states `body.code[pc]? = some op` for every pc of a method body.
Checking such an equation by `rfl` walks `pc` cells of the code list, so the equations of one
method would cost time quadratic in its length. The command instead names the suffix of the
code at each block boundary, proves each named suffix from the one before it with `advance`,
and proves each instruction from the suffix that starts its block with `lookup`. No proof
then walks more than one block, and the equations cost time linear in the method's length.
The lemmas hold for any list; `cil_resolution_facts` reads parameter types, parameter homes and
layout lists through named suffixes the same way.
-/

namespace CIL.CodeSuffix

variable {α : Type} {code suffix next : List α} {start : Nat}

/-- Dropping `count` more elements from the suffix at `start` leaves the suffix at
    `start + count`. -/
theorem advance (count : Nat) (placed : code.drop start = suffix)
    (rest : suffix.drop count = next) : code.drop (start + count) = next := by
  rw [← rest, ← placed, List.drop_drop]

/-- info: 'CIL.CodeSuffix.advance' depends on axioms: [propext] -/
#guard_msgs in #print axioms advance

/-- The element at `index` of the suffix at `start` is the list's element at
    `start + index`. -/
theorem lookup {op : α} (index : Nat) (placed : code.drop start = suffix)
    (found : suffix[index]? = some op) : code[start + index]? = some op := by
  rw [← placed, List.getElem?_drop] at found
  exact found

/-- info: 'CIL.CodeSuffix.lookup' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms lookup

end CIL.CodeSuffix
