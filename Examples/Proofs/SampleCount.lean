import Extracted
import CIL.MethodIdentity
import CIL.Safety.SymbolicExecution
import CIL.Safety.ObjectFields

/-!
# The length of an integer array held in a class field

`SampleArrays.Count(samples)` returns `samples.Values.Length`, which `ldlen` reads from the array
the field holds. Proved: for a whole live array of `length` integers it returns `length` and
changes nothing, and for a null field it throws `NullReferenceException` at the `ldlen`.
-/

open CIL.Safety
open Extracted.Classes
namespace ExampleProof

bind_method count countBody := "System.Int32 Examples.SampleArrays::Count(Examples.Samples)"

/-- A field holding a whole array of `length` integers returns `length` and changes nothing. -/
theorem correctness (memory : Memory) (samples values : Reference) (length : Nat)
    (readable : Samples.Values.Readable memory samples)
    (held : Samples.Values.of memory samples = .address values)
    (whole : WholeArray memory .signed32 values length) :
    ∃ fuel, invoke Extracted.program fuel count [.object (.address samples)] memory =
      .ok (memory.enterActivation, [.scalar (.i32 (BitVec.ofNat 32 length))]) := by
  have entered := readable.frame (Confined.enterActivation [] memory) (by simp)
  have enteredWhole := whole.after_confined (Confined.enterActivation [] memory)
  obtain ⟨formed, located, loaded⟩ := entered.1.facts (entered.2.trans held) enteredWhole
    (by decide)
  cil_checked_steps [formed, located, loaded, enteredWhole.valid, whole.valid]

#print axioms correctness

/-- A field holding null throws `NullReferenceException` at the `ldlen`, pc 2. -/
theorem null_values (memory : Memory) (samples : Reference)
    (readable : Samples.Values.Readable memory samples)
    (held : Samples.Values.of memory samples = .null) :
    ∃ fuel, invoke Extracted.program fuel count [.object (.address samples)] memory =
      .error ⟨count, 2, .thrown .nullReference⟩ := by
  have entered := readable.frame (Confined.enterActivation [] memory) (by simp)
  cil_checked_steps [entered.1.load_null (entered.2.trans held) rfl]

#print axioms null_values

end ExampleProof
