import CIL.Extraction.KernelEquation
import CIL.Safety.ResumableContracts

/-! Nested imported calls, world invariants and fault injection across a `finally` handler. -/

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

/-- A successful run returns the outer sum and records the expected number of requests. -/
private def sumReturned (expected : Nat) (_ : Safety.Memory) (count : Nat)
    (values : List Safety.Value) : Prop :=
  if count == expected && (values matches [.scalar (.i32 13)]) then True else False

/-- Starting past the blocking count lets both imports complete immediately. -/
theorem immediate_return :
    Resumable.Ensures program [slot] 0 handler [] .empty 2 (sumReturned 4) := by
  refine ⟨8, of_eq_true ?_⟩
  cil_kernel_rfl
#print axioms immediate_return

/-- The pending second increment fails even a trivial postcondition. -/
theorem blocked :
    ¬ Resumable.Returns paused (fun _ _ _ => True) := by
  apply of_eq_false
  cil_kernel_rfl
#print axioms blocked

/-- One retry from the updated world completes the same invocation. -/
theorem delayed_return :
    Resumable.Ensures program [slot] 0 handler [] .empty 0 (sumReturned 3) (retries := 1) := by
  refine ⟨8, of_eq_true ?_⟩
  cil_kernel_rfl
#print axioms delayed_return

/-- Count each attempted request without ever answering one. -/
private def waitForever : Handler Nat := fun _ count => (count + 1, none)

/-- Every retry preserves a positive counter, even when the handler never makes progress. -/
theorem positive_after_retries (attempts count : Nat) (execution : Execution)
    (positive : 0 < count) : 0 < (resumeMany waitForever attempts count execution).1 := by
  have kept : Handler.Preserves waitForever (fun world => 0 < world) :=
    fun _ _ _ => Nat.zero_lt_succ _
  exact resumeMany_preserves kept attempts count execution positive
#print axioms positive_after_retries

/-- An arbitrary pending call stays pending through every finite number of attempts. -/
theorem permanently_blocked (attempts count : Nat) (call : Request)
    (continuation : Response → Execution) :
    ¬ Resumable.Returns (resumeMany waitForever attempts count (.request call continuation))
      (fun _ _ _ => True) := by
  induction attempts generalizing count with
  | zero => exact fun impossible => impossible
  | succ attempts ih => exact ih (count + 1)
#print axioms permanently_blocked

/-- Updating the counter while blocking violates an invariant that requires zero. -/
theorem block_breaks_invariant : ¬ Handler.Preserves waitForever (fun count => count = 0) := by
  intro kept
  have unchanged := invoke_preserves kept program [slot] 8 0 [] .empty 0 rfl
  have changed : (resume waitForever 0 (Resumable.invoke program [slot] 8 0 [] .empty)).1 ≠ 0 :=
    by decide +kernel
  exact changed unchanged
#print axioms block_breaks_invariant

/-- Retry the pending increment with an exception instead of a return value. -/
private def raised :=
  resume (fun call _ => ((), some (.raised call.memory (.thrown .nullReference)))) () paused.2

/-- The exception is located in the child, not at the outer call instruction. -/
theorem resume_fault :
    (match raised.2 with
    | .done (.error fault) => fault.location == ⟨1, 2, .thrown .nullReference⟩
    | _ => false) = true := by decide +kernel
#print axioms resume_fault

/-- Uncaught exceptions cannot witness a normal return. -/
theorem exception_fails_post : ¬ Resumable.Returns raised (fun _ _ _ => True) := by
  apply of_eq_false
  cil_kernel_rfl
#print axioms exception_fails_post

/-- Exhausting fuel does not satisfy a postcondition, even with no imports selected. -/
theorem exhausted_fails_post :
    ¬ Resumable.Returns (resume handler 0 (Resumable.invoke program [] 0 0 [] .empty))
      (fun _ _ _ => True) := by
  apply of_eq_false
  cil_kernel_rfl
#print axioms exhausted_fails_post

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

/-- An int caller cannot hide a missing narrowing at the import boundary. -/
private def narrowResult (kind : PrimitiveType) (bits : W32) : Option W32 := do
  let method := { increment with returnType := .primitive kind }
  let target := { slot with
    signature := some ⟨method.owner, "Increment", [], method.returnType, method.parameters⟩ }
  let body : Method :=
    { locals := [], returnsValue := true, links := [(1, .direct 1)],
      declared := { returnType := .primitive .int32 },
      code := [.ldc_i4 1, .call method {}, .ret] }
  let run := Resumable.invoke [body] [target] 6 0 [] .empty
  let .done (.ok (_, [.scalar (.i32 value)])) ←
    advance? run (fun call => some (.returned call.memory [.scalar (.i32 bits)])) | none
  return value

/-- Imported byte and signed byte results truncate and extend like managed returns. -/
theorem narrow_returns :
    (narrowResult .byte 256, narrowResult .sbyte 255) = (some 0, some (-1)) := by
  decide +kernel
#print axioms narrow_returns

/-- An int32 import never receives a 64-bit argument from the child. -/
theorem wrong_argument_width :
    (Resumable.invoke program [slot] 8 1 [.scalar (.i64 1)] .empty matches
      .done (.error ⟨⟨1, 1, .invalidState⟩, _, _, _⟩)) = true := by decide +kernel
#print axioms wrong_argument_width

/-- A constrained call cannot suspend at a static import slot. -/
theorem constrained_import :
    (let flags : CallPrefixes := { constrained := some (.primitive .int32) }
     let body : Method :=
       { locals := [], returnsValue := true, links := [(1, .direct 1)],
         code := [.ldc_i4 1, .call increment flags, .ret] }
     Resumable.invoke [body] [slot] 6 0 [] .empty matches
       .done (.error ⟨⟨0, 1, .invalidState⟩, _, _, _⟩)) = true := by decide +kernel
#print axioms constrained_import

/-- Even an exact class match cannot enter a typed catch without an exception object. -/
theorem raised_without_object :
    (let caught : Extraction.TypeExpr := .atom "Lib" "Failure" .classType
     let body : Method :=
       { locals := [], returnsValue := true, links := [(1, .direct 1)],
         code := [.ldc_i4 1, .call increment {}, .pop, .leave 6,
           .pop, .leave 6, .ldc_i4 7, .ret],
         handlers := [⟨0, 4, 4, 6, .catch caught⟩] }
     let run := Resumable.invoke [body] [slot] 12 0 [] .empty
     advance? run (fun call => some (.raised call.memory (.thrownClass caught))) matches
       some (.done (.error ⟨⟨0, 1, .unsupported _⟩, _, _, _⟩))) = true := by decide +kernel
#print axioms raised_without_object

/-- How `try { Increment(1); } catch (caught) { return 7; } return 0;` ends when the import raises
    `fault`. -/
private def raisedOutcome (fault : ExecutionFault) (caught : String) :
    Option (Except LocatedFault (List Safety.Value)) := do
  let body : Method :=
    { locals := [], returnsValue := true, links := [(1, .direct 1)],
      code := [.ldc_i4 1, .call increment {}, .pop, .leave 6, .pop, .leave 8, .ldc_i4 0, .ret,
        .ldc_i4 7, .ret],
      handlers := [⟨0, 4, 4, 6, .catch (.atom Extraction.runtimeScope caught .classType)⟩] }
  let run := Resumable.invoke [body] [slot] 12 0 [] .empty
  match ← advance? run (fun call => some (.raised call.memory fault)) with
  | .done (.ok (_, values)) => return .ok values
  | .done (.error stopped) => return .error stopped.location
  | .request .. => none

/-- An arithmetic fault an import raises enters a catch of its class or of a base, and passes a
    catch of another class, like the fault of a managed callee. A null dereference names no access
    of the caller, so it stays inconclusive. -/
theorem raised_arithmetic :
    raisedOutcome (.arithmetic .overflow) "System.OverflowException" =
        some (.ok [.scalar (.i32 7)]) ∧
      raisedOutcome (.arithmetic .divideByZero) "System.ArithmeticException" =
        some (.ok [.scalar (.i32 7)]) ∧
      raisedOutcome (.arithmetic .overflow) "System.DivideByZeroException" =
        some (.error ⟨0, 1, .arithmetic .overflow⟩) ∧
      (raisedOutcome (.memory .nullDereference .null 4) "System.NullReferenceException" matches
        some (.error ⟨0, 1, .unsupported _⟩)) = true := by decide +kernel
#print axioms raised_arithmetic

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

/-- Both answers carry the read's memory update through release to the final outcome. -/
theorem cleanup_on_both_paths :
    (do
      let reading ← advance? client (expect "Acquire" (fun memory => .returned memory []))
      let .request call _ := reading | none
      let marker := call.memory.nextIdentity + 1
      let release := expect "Release" (fun memory => .returned memory [])
      let normal ← advance? reading (expect "Read" (fun memory =>
        .returned { memory with nextIdentity := marker } [.scalar (.i32 42)]))
      let failed ← advance? reading (expect "Read" (fun memory =>
        .raised { memory with nextIdentity := marker } (.thrown .invalidOperation)))
      let .request first _ := normal | none
      let .request second _ := failed | none
      let .done (.ok (finalMemory, [.scalar (.i32 42)])) ← advance? normal release | none
      let .done (.error fault) ← advance? failed release | none
      return first.memory.nextIdentity == marker && second.memory.nextIdentity == marker &&
        finalMemory.nextIdentity == marker && fault.memory.nextIdentity == marker &&
        fault.location == ⟨0, 3, .thrown .invalidOperation⟩) = some true := by decide +kernel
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
