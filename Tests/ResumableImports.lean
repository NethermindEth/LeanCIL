import CIL.Safety.ResumableImports

/-! A managed caller adds ten to the result of two successive calls to the same import. -/

namespace Tests.ResumableImports
open CIL CIL.Safety CIL.Safety.Resumable

/-- A static integer function shared by the managed wrapper and the import. -/
private def increment : Extraction.MethodRef :=
  { owner := .atom "Lib" "Counter" .classType, name := name!"Increment", hasThis := false,
    genericArity := 0, returnType := .primitive .int32, parameters := [.primitive .int32] }

/-- The two bodies use the same call shape but only index two is imported. -/
private def program : Program :=
  [{ locals := [], returnsValue := true, links := [(2, .direct 1)],
     code := [.ldc_i4 10, .ldc_i4 1, .call increment {}, .add, .ret] },
   { locals := [], returnsValue := true, links := [(1, .direct 2), (2, .direct 2)],
     code := [.ldarg 0, .call increment {}, .call increment {}, .ret] }]

/-- Slot zero starts after both managed bodies. -/
private def slot : ImportSlot :=
  { identity := "Lib::Counter.Increment", closureDigest := "fixture",
    parameterCount := 1, hasThis := false, returnsValue := true,
    signature := some ⟨increment.owner, "Increment", [], increment.returnType,
      increment.parameters⟩ }

/-- Suspend on the second call only and count requests, including retries. -/
private def handler : Handler Nat := fun call count =>
  match call.arguments with
  | [.scalar (.i32 x)] =>
    (count + 1, if count == 1 then none else some (.returned call.memory [.scalar (.i32 (x+1))]))
  | _ => (count, some (.raised call.memory .invalidState))

/-- The saved computation has not executed the second return or the outer addition. -/
private def paused := resume handler 0 (Resumable.invoke program [slot] 8 0 [] .empty)

/-- Retrying the second request neither replays the first nor loses the outer stack. -/
theorem resumes_once :
    (match paused with
    | (2, .request call _) =>
      call.caller == 1 && call.pc == 2 && call.index == 0 &&
      match resume handler paused.1 paused.2 with
      | (3, .done (.ok (_, [.scalar (.i32 13)]))) => true
      | _ => false
    | _ => false) = true := by decide +kernel
#print axioms resumes_once

/-- The exception is located in the child, not at the outer call instruction. -/
theorem resume_fault :
    (match (resume (fun call _ => ((), some (.raised call.memory (.thrown .nullReference))))
        () paused.2).2 with
    | .done (.error fault) => fault.location == ⟨1, 2, .thrown .nullReference⟩
    | _ => false) = true := by decide +kernel
#print axioms resume_fault

/-- The caller cannot consume a response of the wrong width. -/
theorem wrong_width :
    (match (resume (fun call _ => ((), some (.returned call.memory [.scalar (.i64 2)])))
        () paused.2).2 with
    | .done (.error fault) => fault.location == ⟨1, 2, .invalidState⟩
    | _ => false) = true := by decide +kernel
#print axioms wrong_width

/-- A mismatched slot cannot turn an unresolved call into a request. -/
theorem wrong_slot :
    (match Resumable.invoke program [{ slot with parameterCount := 0 }] 8 0 [] .empty with
    | .done (.error fault) => fault.location == ⟨1, 1, .invalidState⟩
    | _ => false) = true := by decide +kernel
#print axioms wrong_slot

end Tests.ResumableImports
