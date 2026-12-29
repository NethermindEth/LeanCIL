import CIL.Safety.ResumableImports

/-! Nested imported calls and deterministic fault injection across a `finally` handler. -/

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

/-- `Acquire(7); try { return Read(7); } finally { Release(7); }` -/
private def client : Execution :=
  let acquire := { increment with name := name!"Acquire", returnType := .void }
  let fetch := { increment with name := name!"Read" }
  let release := { acquire with name := name!"Release" }
  let body : Method := {
    locals := [.i32 0], localKinds := [.word32], returnsValue := true,
    links := [(1, .direct 1), (3, .direct 2), (7, .direct 3)],
    handlers := [⟨2, 6, 6, 9, .finally⟩],
    code := [.ldc_i4 7, .call acquire {}, .ldc_i4 7, .call fetch {}, .stloc 0, .leave 9,
      .ldc_i4 7, .call release {}, .endfinally, .ldloc 0, .ret] }
  let imported (name : String) (method : Extraction.MethodRef) : ImportSlot :=
    { slot with
      identity := "Lib::Counter." ++ name, returnsValue := method.returnType != .void,
      signature := some ⟨method.owner, name, [], method.returnType, method.parameters⟩ }
  Resumable.invoke [body] [imported "Acquire" acquire, imported "Read" fetch,
    imported "Release" release] 12 0 [] .empty

/-- Refuse to answer an unexpected interaction, including a different resource argument. -/
private def expect (name : String) (answer : Safety.Memory → Response) (call : Request) :
    Option Response := do
  guard (call.slot.identity == "Lib::Counter." ++ name)
  let [.scalar (.i32 7)] := call.arguments | none
  return answer call.memory

/-- Both answers to the very same read must reach release before returning or propagating. -/
theorem cleanup_on_both_paths :
    (do
      let reading ← advance? client (expect "Acquire" (fun memory => .returned memory []))
      let release := expect "Release" (fun memory => .returned memory [])
      let normal ← advance? reading (expect "Read" (fun m => .returned m [.scalar (.i32 42)]))
      let failed ← advance? reading (expect "Read" (fun m => .raised m (.thrown .invalidOperation)))
      let .done (.ok (_, [.scalar (.i32 42)])) ← advance? normal release | none
      let .done (.error fault) ← advance? failed release | none
      return fault.location == ⟨0, 3, .thrown .invalidOperation⟩) = some true := by decide +kernel
#print axioms cleanup_on_both_paths

/-- A script cannot skip acquisition or supply an extra answer after a fault. -/
theorem unexpected_interactions_refused :
    (advance? client (expect "Read" (fun m => .returned m [.scalar (.i32 1)]))).isNone &&
    (match advance? client (expect "Acquire" (fun m => .raised m (.thrown .invalidOperation))) with
    | some stopped@(.done (.error fault)) =>
      fault.location == ⟨0, 1, .thrown .invalidOperation⟩ &&
        (advance? stopped (fun call => some (.returned call.memory []))).isNone
    | _ => false) := by decide +kernel
#print axioms unexpected_interactions_refused

end Tests.ResumableImports
