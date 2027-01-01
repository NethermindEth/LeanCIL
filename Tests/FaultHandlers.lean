import Tests.Support
import CIL.Safety.ExecutionClasses

/-!
# Typed handlers of faulting instructions

Hand-written methods whose protected range divides, adds with an overflow check or accesses memory
through a null managed pointer. The exception the CLR throws there enters a catch of its class or
of a base of its class, passes any other catch, and runs the finally handlers it crosses before an
outer catch receives it or it leaves the method. A catch receives a fresh object of the exception's
class whose fields cannot be read, and a null dereference fault the CLR does not raise stays
inconclusive in a protected range.
-/

set_option maxRecDepth 4096

namespace Tests.FaultHandlers

open CIL CIL.Safety CIL.Extraction

/-- A CoreLib class as an assembly compiled against `System.Runtime` names it in a catch clause. -/
private def referenced (name : String) : TypeExpr := .atom runtimeScope name .classType

/-- A CoreLib class as CoreLib itself names it. -/
private def defined (name : ClassName) : TypeExpr := .object coreLibraryScope name

private def overflow : TypeExpr := referenced "System.OverflowException"
private def divideByZero : TypeExpr := referenced "System.DivideByZeroException"
private def nullReference : TypeExpr := referenced "System.NullReferenceException"
private def arithmetic : TypeExpr := referenced "System.ArithmeticException"
private def systemException : TypeExpr := referenced "System.SystemException"
private def exception : TypeExpr := referenced "System.Exception"
private def invalidOperation : TypeExpr := referenced "System.InvalidOperationException"

/-- The least 32-bit signed number, whose quotient by minus one overflows. -/
private def minimum : Safety.Value := .scalar (.i32 0x80000000)

/-- A 32-bit argument. -/
private def number (value : W32) : Safety.Value := .scalar (.i32 value)

/-- What a run of method zero returns, or where and how it stops. -/
private def outcome (program : Program) (arguments : List Safety.Value) :
    Except LocatedFault (List Safety.Value) :=
  (invoke program 32 0 arguments Tests.caller).map Prod.snd

/-- `try { arguments; operation; } catch (caught) { return 7; } return 0;` for an operation that
    leaves `results` values. -/
private def guarded (operation : Instruction) (caught : TypeExpr) (results : Nat := 1) : Method :=
  { code := [.ldarg 0, .ldarg 1, operation] ++ List.replicate results .pop ++
      List.replicate (2 - results) .nop ++ [.leave 8, .pop, .leave 10, .ldc_i4 0, .ret,
        .ldc_i4 7, .ret]
    locals := []
    returnsValue := true
    handlers := [⟨0, 6, 6, 8, .catch caught⟩] }

/-- A zero divisor enters a catch of its class or of any base, up to `System.Object`. -/
theorem divide_by_zero_caught :
    let run := fun caught => outcome [guarded .div caught] [number 5, number 0]
    ([divideByZero, arithmetic, systemException, exception, referenced "System.Object",
      defined "System.DivideByZeroException", defined "System.Object"].all
      fun caught => decide (run caught = .ok [number 7])) = true ∧
    outcome [guarded .rem_un divideByZero] [number 5, number 0] = .ok [number 7] := by
  exact ⟨by cil_kernel_rfl, by cil_kernel_rfl⟩
#print axioms divide_by_zero_caught

/-- An overflow enters a catch of its class or of a base, from a division, a checked sum and a
    checked conversion. -/
theorem overflow_caught :
    let run := fun operation caught =>
      outcome [guarded operation caught] [minimum, number 0xffffffff]
    run .div overflow = .ok [number 7] ∧ run .add_ovf overflow = .ok [number 7] ∧
    run .add_ovf_un arithmetic = .ok [number 7] ∧
    run (.conv_ovf .u1) exception = .ok [number 7] := by
  exact ⟨by cil_kernel_rfl, by cil_kernel_rfl, by cil_kernel_rfl, by cil_kernel_rfl⟩
#print axioms overflow_caught

/-- A catch of an unrelated class, or of a sibling under `ArithmeticException`, lets the fault
    leave the method at the instruction that raised it. -/
theorem unmatched_catch :
    outcome [guarded .div overflow] [number 5, number 0] =
      .error ⟨0, 2, .arithmetic .divideByZero⟩ ∧
    outcome [guarded .div invalidOperation] [number 5, number 0] =
      .error ⟨0, 2, .arithmetic .divideByZero⟩ ∧
    outcome [guarded .add_ovf divideByZero] [minimum, number 0xffffffff] =
      .error ⟨0, 2, .arithmetic .overflow⟩ := by
  exact ⟨by cil_kernel_rfl, by cil_kernel_rfl, by cil_kernel_rfl⟩
#print axioms unmatched_catch

/-- A catch class of the same name from another assembly is not known to differ, so the outcome is
    inconclusive. -/
theorem shadowed_catch :
    (outcome [guarded .div (.object "Other" "System.DivideByZeroException")] [number 5, number 0]
      matches .error ⟨0, 2, .unsupported _⟩) = true := by
  cil_kernel_rfl
#print axioms shadowed_catch

/-- A faultless run passes its catch. -/
theorem no_fault : outcome [guarded .div divideByZero] [number 6, number 2] = .ok [number 0] := by
  cil_kernel_rfl
#print axioms no_fault

/-- The null managed pointer. -/
private def null : Safety.Value := .reference .null

/-- `try { pointer; operation; } catch (caught) { return 7; } return 0;` for an access through the
    argument, storing 5 when `stores`. -/
private def access (operation : Instruction) (caught : TypeExpr) (stores := false) (results := 1) :
    Method :=
  { guarded operation caught with
    code := (if stores then [.ldarg 0, .ldc_i4 5, operation] else [.nop, .ldarg 0, operation]) ++
      List.replicate results .pop ++ List.replicate (2 - results) .nop ++
      [.leave 8, .pop, .leave 10, .ldc_i4 0, .ret, .ldc_i4 7, .ret] }

/-- Each load, store and initialization through the null managed pointer enters a catch of
    `NullReferenceException` or of a base, and passes an arithmetic one. -/
theorem null_access_caught :
    let int : TypeExpr := .primitive .int32
    let run := fun operation caught stores results =>
      outcome [access operation caught stores results] [null]
    run (.ldind .i4) nullReference false 1 = .ok [number 7] ∧
    run (.ldobj int) systemException false 1 = .ok [number 7] ∧
    run (.stind .i4) nullReference true 0 = .ok [number 7] ∧
    run (.stobj int) exception true 0 = .ok [number 7] ∧
    run (.initobj int) nullReference false 0 = .ok [number 7] ∧
    outcome [access (.ldind .i4) nullReference] [.readOnlyReference .null] = .ok [number 7] ∧
    (run (.ldind .i4) arithmetic false 1 matches
      .error ⟨0, 2, .memory .nullDereference .null _⟩) = true := by
  exact ⟨by cil_kernel_rfl, by cil_kernel_rfl, by cil_kernel_rfl, by cil_kernel_rfl,
    by cil_kernel_rfl, by cil_kernel_rfl, by cil_kernel_rfl⟩
#print axioms null_access_caught

/-- `try { *destination = *source; } catch (NullReferenceException) { return 7; } return 0;` -/
private def copied : Method :=
  { guarded (.cpobj (.primitive .int32)) nullReference 0 with
    code := [.ldarg 0, .ldarg 1, .cpobj (.primitive .int32), .nop, .nop, .leave 8, .pop, .leave 10,
      .ldc_i4 0, .ret, .ldc_i4 7, .ret] }

/-- A typed copy faults on a null source or destination. -/
theorem null_copy_caught :
    outcome [copied] [Tests.reference, null] = .ok [number 7] ∧
    outcome [copied] [null, Tests.reference] = .ok [number 7] ∧
    outcome [copied] [Tests.reference, Tests.reference] = .ok [number 0] := by
  exact ⟨by cil_kernel_rfl, by cil_kernel_rfl, by cil_kernel_rfl⟩
#print axioms null_copy_caught

/-- `Unsafe.ByteOffset` on bytes. -/
private def byteOffset : MethodRef :=
  { owner := unsafeOwner, name := name!"ByteOffset", hasThis := false, genericArity := 1,
    returnType := .primitive .intPtr, methodArguments := [.primitive .byte],
    parameters := [.byref (.primitive .byte), .byref (.primitive .byte)] }

/-- The distance between two byte references, outside any protected range. -/
private def distance : Method :=
  { code := [.ldarg 0, .ldarg 1, .call byteOffset, .ret], locals := [], returnsValue := true }

/-- The CLR subtracts two null pointers without an exception, where the model has a null
    dereference fault, so a protected range is inconclusive, as it is for an access outside an
    allocation. -/
theorem other_memory_faults_inconclusive :
    outcome [distance] [null, null] = .error ⟨0, 2, .memory .nullDereference .null 0⟩ ∧
    (outcome [guarded (.call byteOffset) nullReference] [null, null] matches
      .error ⟨0, 2, .unsupported _⟩) = true ∧
    (outcome [access (.ldind .i4) exception] [.reference (.address ⟨0, 8⟩)] matches
      .error ⟨0, 2, .unsupported _⟩) = true := by
  exact ⟨by cil_kernel_rfl, by cil_kernel_rfl, by cil_kernel_rfl⟩
#print axioms other_memory_faults_inconclusive

/-- `try { try { operation; } finally { local = 1; } } catch (caught) { } return local;` -/
private def cleaned (operation : Instruction) (caught : TypeExpr) : Method :=
  { code := [.ldarg 0, .ldarg 1, operation, .pop, .leave 11, .ldc_i4 1, .stloc 0, .endfinally, .nop,
      .pop, .leave 11, .ldloc 0, .ret]
    locals := [.i32 0], localKinds := [.word32], returnsValue := true
    handlers := [⟨0, 5, 5, 8, .finally⟩, ⟨0, 9, 9, 11, .catch caught⟩] }

/-- `cleaned` with one operand, the address `operation` reads through. -/
private def cleanedAccess (operation : Instruction) (caught : TypeExpr) : Method :=
  { cleaned operation caught with
    code := .nop :: .ldarg 0 :: (cleaned operation caught).code.drop 2 }

/-- The finally handler runs before the outer catch receives the fault it raised again. -/
theorem finally_then_caught :
    outcome [cleaned .div divideByZero] [number 5, number 0] = .ok [number 1] ∧
    outcome [cleaned .add_ovf arithmetic] [minimum, number 0xffffffff] = .ok [number 1] ∧
    outcome [cleanedAccess (.ldind .i4) nullReference] [null] = .ok [number 1] := by
  exact ⟨by cil_kernel_rfl, by cil_kernel_rfl, by cil_kernel_rfl⟩
#print axioms finally_then_caught

/-- The exception an uncaught fault raised, with its location. -/
private def uncaught (program : Program) (arguments : List Safety.Value) :
    Option (LocatedFault × Option RaisedException) :=
  match invokeWithFaultState program 32 0 arguments Tests.caller with
  | .ok _ => none
  | .error state => some (state.location, state.raised)

/-- A fault that leaves through a finally handler keeps the location and fault of the instruction
    that raised it, and names the exception the CLR throws. -/
theorem finally_then_uncaught :
    uncaught [cleaned .div invalidOperation] [number 5, number 0] =
      some (⟨0, 2, .arithmetic .divideByZero⟩, some (.runtime .divideByZero)) ∧
    uncaught [cleaned .add_ovf invalidOperation] [minimum, number 0xffffffff] =
      some (⟨0, 2, .arithmetic .overflow⟩, some (.runtime .overflow)) ∧
    uncaught [cleanedAccess (.ldind .i4) invalidOperation] [null] =
      some (⟨0, 2, .memory .nullDereference .null 4⟩, some (.runtime .nullReference)) := by
  exact ⟨by cil_kernel_rfl, by cil_kernel_rfl, by cil_kernel_rfl⟩
#print axioms finally_then_uncaught

/-- A caller that passes its arguments to method one in a protected range. -/
private def caller (caught : TypeExpr) : Method :=
  { guarded (.call (Tests.callee 2)) caught with links := [(2, .direct 1)] }

/-- A callee without clauses that divides its arguments. -/
private def divider : Method :=
  { code := [.ldarg 0, .ldarg 1, .div, .ret], locals := [], returnsValue := true }

/-- A callee without clauses that reads through its first argument. -/
private def reader : Method :=
  { divider with code := [.ldarg 0, .ldind .i4, .ret] }

/-- The caller's catch takes a fault of its callee, and an unrelated catch leaves the callee's
    location. -/
theorem callee_fault_caught :
    outcome [caller divideByZero, divider] [number 5, number 0] = .ok [number 7] ∧
    outcome [caller nullReference, reader] [null, number 0] = .ok [number 7] ∧
    outcome [caller overflow, divider] [number 5, number 0] =
      .error ⟨1, 2, .arithmetic .divideByZero⟩ := by
  exact ⟨by cil_kernel_rfl, by cil_kernel_rfl, by cil_kernel_rfl⟩
#print axioms callee_fault_caught

/-- A null dereference fault that the CLR does not raise stays inconclusive when it comes from a
    callee, in a typed catch and through a finally handler that would raise it again. -/
theorem callee_unraised_inconclusive :
    (outcome [caller nullReference, distance] [null, null] matches
      .error ⟨0, 2, .unsupported _⟩) = true ∧
    (outcome [{ cleaned (.call (Tests.callee 2)) nullReference with links := [(2, .direct 1)] },
      distance] [null, null] matches .error ⟨0, 2, .unsupported _⟩) = true := by
  exact ⟨by cil_kernel_rfl, by cil_kernel_rfl⟩
#print axioms callee_unraised_inconclusive

/-- `try { try { left / right; } handler } catch (outer) { return 7; } return 0;` for a handler of
    five instructions that reads through the third argument. -/
private def nested (kind : HandlerKind) (handler : List Instruction) (outer : TypeExpr) : Method :=
  { code := [.ldarg 0, .ldarg 1, .div, .pop, .leave 10] ++ handler ++
      [.leave 13, .pop, .leave 15, .ldc_i4 0, .ret, .ldc_i4 7, .ret]
    locals := [], returnsValue := true
    handlers := [⟨0, 5, 5, 10, kind⟩, ⟨0, 11, 11, 13, .catch outer⟩] }

/-- A fault in a handler enters the clause around it and never the handler's own clause. In a
    finally handler it replaces the fault being unwound, so a catch of the first fault's class does
    not run. -/
theorem handler_fault_enters_outer :
    let readsInCatch := nested (.catch exception) [.pop, .ldarg 2, .ldind .i4, .pop, .leave 10]
    let readsInFinally := nested .finally [.ldarg 2, .ldind .i4, .pop, .nop, .endfinally]
    let run := fun method right => outcome [method] [number 5, number right, null]
    run (readsInCatch nullReference) 0 = .ok [number 7] ∧
    run (readsInCatch divideByZero) 0 = .error ⟨0, 7, .memory .nullDereference .null 4⟩ ∧
    run (readsInFinally nullReference) 0 = .ok [number 7] ∧
    run (readsInFinally nullReference) 1 = .ok [number 7] ∧
    run (readsInFinally divideByZero) 0 = .error ⟨0, 6, .memory .nullDereference .null 4⟩ := by
  exact ⟨by cil_kernel_rfl, by cil_kernel_rfl, by cil_kernel_rfl, by cil_kernel_rfl,
    by cil_kernel_rfl⟩
#print axioms handler_fault_enters_outer

/-- `try { return left / right; } catch (Exception error) { handler }`, where `handler` starts with
    the caught object on the stack. -/
private def handled (handler : List Instruction) : Method :=
  { code := [.ldarg 0, .ldarg 1, .div, .pop, .leave 5, .nop, .ldc_i4 0, .ret] ++ handler
    locals := [], returnsValue := true
    handlers := [⟨0, 5, 8, 8 + handler.length, .catch exception⟩] }

/-- The caught object is an instance of the exception's class, so throwing it again raises that
    class, and a type test for a sibling class gives null. -/
theorem caught_object_class :
    outcome [handled [.throw]] [number 5, number 0] = .error ⟨0, 8, .thrown .divideByZero⟩ ∧
    outcome [handled [.isinst (defined "System.ArithmeticException"), .throw]]
      [number 5, number 0] = .error ⟨0, 9, .thrown .divideByZero⟩ ∧
    outcome [handled [.isinst (defined "System.OverflowException"), .throw]]
      [number 5, number 0] =
      .error ⟨0, 9, .thrown .nullReference⟩ := by
  exact ⟨by cil_kernel_rfl, by cil_kernel_rfl, by cil_kernel_rfl⟩
#print axioms caught_object_class

/-- The object a catch receives is fresh, has the exception's class, and gives no access to its
    fields. -/
theorem caught_object_opaque :
    (match allocateFaultException Tests.caller .overflow with
      | .ok (object, after) =>
        decide (object.allocation = Tests.caller.nextIdentity) &&
        (runtimeTypeOf after object matches .ok ⟨_, [_, _, _]⟩) &&
        (loadValue after (.address object) 4 matches .error (.memory .unreadable _ _))
      | .error _ => false) = true := by
  cil_kernel_rfl
#print axioms caught_object_opaque

/-- A heap budget below the object's size leaves the catch inconclusive, and a finally handler and
    an uncaught fault need no object. -/
theorem exhausted_heap :
    let small := { Tests.caller with heapBudget := some (faultExceptionSize - 1) }
    let exact := { Tests.caller with heapBudget := some faultExceptionSize }
    let run := fun program memory =>
      (invoke program 32 0 [number 5, number 0] memory).map fun result =>
        (result.1.heapBudget, result.2)
    (run [guarded .div divideByZero] small matches .error ⟨0, 2, .unsupported _⟩) = true ∧
    run [guarded .div divideByZero] exact = .ok (some 0, [number 7]) ∧
    run [cleaned .div invalidOperation] small = .error ⟨0, 2, .arithmetic .divideByZero⟩ := by
  exact ⟨by cil_kernel_rfl, by cil_kernel_rfl, by cil_kernel_rfl⟩
#print axioms exhausted_heap

/-- A catalog agrees with the exceptions of faulting instructions when it lists none of them, or
    lists one with the bases CoreLib gives it; a program without allocating sites then keeps the
    agreement through its catches. -/
theorem fault_classes_checked :
    let program : Program := [guarded .div divideByZero]
    ObjectSitesConsistent [] program ∧
    ObjectSitesConsistent [FaultException.divideByZero.type] program ∧
    ¬ ObjectSitesConsistent [⟨FaultException.divideByZero.type.identity, []⟩] program := by
  decide
#print axioms fault_classes_checked

end Tests.FaultHandlers
