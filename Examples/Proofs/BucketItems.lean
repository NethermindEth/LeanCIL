import Extracted
import CIL.MethodIdentity
import CIL.Safety.SymbolicExecution
import CIL.Safety.ObjectFields
import CIL.Safety.ReferenceArrayElements

/-!
# An array of class references held in a class field

`Examples.Bucket` holds its `Items`, an array of nodes, in a field. The field's slot holds the
array's reference like any class-typed field, so `Bucket.Items` is a `ReferenceField` and the
array it names has the elements of `ReferenceArray`. `NodeArrays.First(bucket)` returns
`bucket.Items[0]`. Proved: it returns the node the first element holds and changes nothing,
throws `NullReferenceException` at the `ldelem.ref` when the field holds null, and
`IndexOutOfRangeException` there for an empty array.
-/

open CIL.Safety
open Extracted.Classes
namespace ExampleProof

/-- The class identity of `Examples.Node`. -/
def nodeType : CIL.Extraction.TypeExpr :=
  .object "Examples, Version=1.0.0.0, Culture=neutral, PublicKeyToken=null" "Examples.Node"

bind_method first firstBody := "Examples.Node Examples.NodeArrays::First(Examples.Bucket)"

/-- A bucket whose array holds a live node first returns that node and changes nothing. -/
theorem correctness (memory : Memory) (bucket items target : Reference) (length : Nat)
    (readable : Bucket.Items.Readable memory bucket)
    (array : Bucket.Items.of memory bucket = .address items)
    (element : ReferenceArray.Readable memory items nodeType length 0)
    (held : ReferenceArray.of memory items 0 = .address target)
    (live : LiveObject memory target) :
    ∃ fuel, invoke Extracted.program fuel first [.object (.address bucket)] memory =
      .ok (memory.enterActivation, [.object (.address target)]) := by
  have entered := readable.frame (Confined.enterActivation [] memory) (by simp)
  have enteredElement := element.frame (Confined.enterActivation [] memory) (by simp)
  have enteredLive := live.after_confined (Confined.enterActivation [] memory)
  have loaded := enteredElement.1.facts (enteredElement.2.trans held) enteredLive
  cil_checked_steps [entered.1.facts (entered.2.trans array) enteredElement.1.object,
    loaded.1, loaded.2]

#print axioms correctness

/-- A bucket whose field holds null throws `NullReferenceException` at the `ldelem.ref`, pc 3:
    the field load succeeds and pushes the null it reads. -/
theorem null_items (memory : Memory) (bucket : Reference)
    (readable : Bucket.Items.Readable memory bucket)
    (array : Bucket.Items.of memory bucket = .null) :
    ∃ fuel, invoke Extracted.program fuel first [.object (.address bucket)] memory =
      .error ⟨first, 3, .thrown .nullReference⟩ := by
  have entered := readable.frame (Confined.enterActivation [] memory) (by simp)
  cil_checked_steps [entered.1.load_null (entered.2.trans array)]

#print axioms null_items

/-- A bucket holding an empty array throws `IndexOutOfRangeException` at the `ldelem.ref`. -/
theorem empty_items (memory : Memory) (bucket items : Reference)
    (readable : Bucket.Items.Readable memory bucket)
    (array : Bucket.Items.of memory bucket = .address items)
    (live : ReferenceArray.Live memory items nodeType 0) :
    ∃ fuel, invoke Extracted.program fuel first [.object (.address bucket)] memory =
      .error ⟨first, 3, .thrown .indexOutOfRange⟩ := by
  have entered := readable.frame (Confined.enterActivation [] memory) (by simp)
  have enteredLive := live.after_confined (Confined.enterActivation [] memory)
  cil_checked_steps [entered.1.facts (entered.2.trans array) enteredLive.object,
    enteredLive.slot_outside (index := 0) (Nat.le_refl _)]

#print axioms empty_items

end ExampleProof
