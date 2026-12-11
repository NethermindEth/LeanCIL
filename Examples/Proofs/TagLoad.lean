import Extracted
import CIL.MethodIdentity
import CIL.Safety.SymbolicExecution
import CIL.Safety.ObjectFields
import CIL.Safety.ReferenceArrayElements

/-!
# Loading an opaque reference from an array of strings

`TagArrays.Take(tagged, tags, index)` stores `tags[index]` into `tagged.Tag`. The element is a
string the model never reads through: it is loaded and stored as the reference it is. Proved:
the field ends up holding the element's string, or null, changing that field alone, and an index
past the length throws `IndexOutOfRangeException` at the `ldelem.ref`.
-/

open CIL.Safety
open Extracted.Classes
namespace ExampleProof

/-- The class identity of `System.String`, outside the model. -/
def textType : CIL.Extraction.TypeExpr := .object CIL.Extraction.runtimeScope "System.String"

bind_method take takeBody :=
  "System.Void Examples.TagArrays::Take(Examples.Tagged,System.String[],System.Int32)"

/-- The string an element holds becomes the tag, and only the tag's slot changes. -/
theorem correctness (memory : Memory) (tagged tags text : Reference) (length : Nat)
    (index : BitVec 32) (owned : Tagged.Tag.Owned memory tagged)
    (readable : ReferenceArray.Readable memory tags textType length index.toNat)
    (held : ReferenceArray.of memory tags index.toNat = .address text)
    (live : LiveObject memory text) :
    ∃ fuel final, invoke Extracted.program fuel take
        [.object (.address tagged), .object (.address tags), .scalar (.i32 index)] memory =
        .ok (final, []) ∧
      Confined [Tagged.Tag.entry tagged] memory final ∧
      Tagged.Tag.Holds final tagged (.address text) := by
  have entered := readable.frame (Confined.enterActivation [] memory) (by simp)
  have enteredLive := live.after_confined (Confined.enterActivation [] memory)
  have loaded := entered.1.facts (entered.2.trans held) enteredLive
  have enteredOwned := owned.after_confined (Confined.enterActivation [] memory) (by simp)
  obtain ⟨stored, framed, holds⟩ := enteredOwned.store enteredLive
  rw [exists_comm]
  simp only [exists_and_right]
  refine ⟨_, ?_, (Confined.enterActivation _ _).trans framed, holds⟩
  cil_checked_steps [loaded.1, loaded.2, stored]

#print axioms correctness

/-- A null element becomes a null tag. -/
theorem takes_null (memory : Memory) (tagged tags : Reference) (length : Nat)
    (index : BitVec 32) (owned : Tagged.Tag.Owned memory tagged)
    (readable : ReferenceArray.Readable memory tags textType length index.toNat)
    (held : ReferenceArray.of memory tags index.toNat = .null) :
    ∃ fuel final, invoke Extracted.program fuel take
        [.object (.address tagged), .object (.address tags), .scalar (.i32 index)] memory =
        .ok (final, []) ∧
      Tagged.Tag.Holds final tagged .null := by
  have entered := readable.frame (Confined.enterActivation [] memory) (by simp)
  have loaded := entered.1.facts_null (entered.2.trans held)
  have enteredOwned := owned.after_confined (Confined.enterActivation [] memory) (by simp)
  obtain ⟨stored, -, holds⟩ := enteredOwned.store_formed (value := .null) rfl
  rw [exists_comm]
  simp only [exists_and_right]
  refine ⟨_, ?_, holds⟩
  cil_checked_steps [loaded.1, loaded.2, stored]

#print axioms takes_null

/-- An index at or past the length throws `IndexOutOfRangeException` at the `ldelem.ref`, pc 3. -/
theorem index_out_of_range (memory : Memory) (tagged tags : Reference) (length : Nat)
    (index : BitVec 32) (object : LiveObject memory tagged)
    (live : ReferenceArray.Live memory tags textType length) (outside : length ≤ index.toNat) :
    ∃ fuel, invoke Extracted.program fuel take
        [.object (.address tagged), .object (.address tags), .scalar (.i32 index)] memory =
      .error ⟨take, 3, .thrown .indexOutOfRange⟩ := by
  cil_checked_steps [
    (live.after_confined (Confined.enterActivation [] memory)).slot_outside outside]

#print axioms index_out_of_range

end ExampleProof
