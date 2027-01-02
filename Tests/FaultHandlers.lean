import Tests.Support
import CIL.Safety.Linking
import CIL.Safety.ExecutionClasses
import CIL.Safety.ExecutionEquivalence
import CIL.Safety.ExecutionPrefixes

/-!
# Typed handlers of faulting instructions

Hand-written methods whose protected range divides, adds with an overflow check or accesses memory
through a null managed pointer, by an instruction or a library call. The exception the CLR throws
there enters a catch of its class or of a base of its class, passes any other catch, and runs the
finally handlers it crosses before an outer catch receives it or it leaves the method. A catch
receives a fresh object of the exception's class whose fields cannot be read. A null dereference
fault the CLR does not raise stays inconclusive in a protected range.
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

/-- Two writable 8-byte allocations of the caller at 8-byte alignment, so an aligned block copy has
    operands that do not overlap. -/
private def memory : Safety.Memory where
  allocations := fun id => if id ≤ 1 then some ⟨.callerStack, ⟨8, 8, []⟩, true, [8]⟩ else none
  cells := fun _ _ => ⟨0, true⟩
  views := [⟨0, 0, 8, true, true⟩, ⟨1, 0, 8, true, true⟩]
  nextIdentity := 2

private def first : Safety.Value := .reference (.address ⟨0, 0⟩)
private def second : Safety.Value := .reference (.address ⟨1, 0⟩)

/-- A writable or read-only view of `length` bytes of the second allocation. -/
private def bytes (length : Nat) (writable : Bool) : Safety.Value :=
  .bufferSpan ⟨.address ⟨1, 0⟩, length, 1, writable⟩

/-- An operation, the operands it takes from the bottom of the stack up, which of them are
    addresses, and how many values it leaves. -/
private structure Access where
  operation : Instruction
  operands : List Safety.Value
  addresses : List Nat
  results : Nat

/-- A call of a library method. -/
private def library (owner : TypeExpr) (name : MetadataName) (parameters : List TypeExpr)
    (result : TypeExpr) (arguments : List TypeExpr := []) (hasThis := false) : Instruction :=
  .call {
    owner, name, hasThis, genericArity := arguments.length, methodArguments := arguments,
    parameters, returnType := result }

private def byte : TypeExpr := .primitive .byte
private def int : TypeExpr := .primitive .int32
private def uint : TypeExpr := .primitive .uint32
private def ulong : TypeExpr := .primitive .uint64
private def boolean : TypeExpr := .primitive .boolean
private def math : TypeExpr := .atom runtimeScope "System.Math" .classType
private def marshal : TypeExpr :=
  .atom runtimeScope "System.Runtime.InteropServices.MemoryMarshal" .classType
private def binary : TypeExpr :=
  .atom spanMemoryScope "System.Buffers.Binary.BinaryPrimitives" .classType
private def vector64 : TypeExpr :=
  .atom intrinsicsScope "System.Runtime.Intrinsics.Vector64" .classType
private def words : TypeExpr :=
  .apply (.constructor intrinsicsScope "System.Runtime.Intrinsics.Vector64`1") ulong
private def nullable : TypeExpr := .apply (.constructor runtimeScope "System.Nullable`1") uint
private def spanOf (name : String) : TypeExpr := .apply (.constructor runtimeScope name) byte
private def readOnlyBytes : TypeExpr := spanOf "System.ReadOnlySpan`1"
private def writableBytes : TypeExpr := spanOf "System.Span`1"

/-- `Unsafe.CopyBlock` or `Unsafe.CopyBlockUnaligned` of `count` bytes. -/
private def copyBlock (name : MetadataName) (count : W32) : Access :=
  ⟨library unsafeOwner name [.byref byte, .byref byte, uint] .void, [first, second, number count],
    [0, 1], 0⟩

/-- `Unsafe.InitBlock` or `Unsafe.InitBlockUnaligned` of `count` bytes. -/
private def initBlock (name : MetadataName) (count : W32) : Access :=
  ⟨library unsafeOwner name [.byref byte, byte, uint] .void, [first, number 5, number count],
    [0], 0⟩

/-- `MemoryMarshal.Write` or `TryWrite` of an integer into `length` bytes. -/
private def writeValue (name : MetadataName) (trying : Bool) (length : Nat) : Access :=
  ⟨library marshal name [writableBytes, .byref uint] (if trying then boolean else .void)
    [uint], [bytes length true, first], [1], if trying then 1 else 0⟩

/-- `Vector64.StoreUnsafe` at an element offset. -/
private def storeAt (offset : W64) : Access :=
  ⟨library vector64 name!"StoreUnsafe" [words, .byref ulong, .primitive .uintPtr] .void [ulong],
    [.scalar (.i64 5), first, .scalar (.i64 offset)], [1], 0⟩

/-- An access of each family for which the CLR throws `NullReferenceException` when an address is
    null. -/
private def accesses : List Access := [
  -- Typed instructions
  ⟨.ldind .i4, [first], [0], 1⟩, ⟨.ldobj int, [first], [0], 1⟩, ⟨.initobj int, [first], [0], 0⟩,
  ⟨.stind .i4, [first, number 5], [0], 0⟩, ⟨.stobj int, [first, number 5], [0], 0⟩,
  ⟨.cpobj int, [first, second], [0, 1], 0⟩,
  -- Blocks
  ⟨.cpblk 1, [first, second, number 4], [0, 1], 0⟩,
  ⟨.initblk 1, [first, number 5, number 4], [0], 0⟩,
  copyBlock name!"CopyBlock" 8, copyBlock name!"CopyBlockUnaligned" 3,
  initBlock name!"InitBlock" 8, initBlock name!"InitBlockUnaligned" 3,
  -- `Unsafe` transfers
  ⟨library unsafeOwner name!"ReadUnaligned" [.byref byte] uint [uint], [first], [0], 1⟩,
  ⟨library unsafeOwner name!"WriteUnaligned" [.byref byte, uint] .void [uint],
    [first, number 5], [0], 0⟩,
  ⟨library unsafeOwner name!"Read" [.pointer .void] uint [uint], [first], [0], 1⟩,
  ⟨library unsafeOwner name!"Write" [.pointer .void, uint] .void [uint],
    [first, number 5], [0], 0⟩,
  -- Vectors
  ⟨library vector64 name!"LoadUnsafe" [.byref ulong] words [ulong], [first], [0], 1⟩,
  ⟨library vector64 name!"StoreUnsafe" [words, .byref ulong] .void [ulong],
    [.scalar (.i64 5), first], [1], 0⟩,
  storeAt 0,
  -- Out parameters
  ⟨library math name!"DivRem" [int, int, .byref int] int, [number 7, number 2, first], [2], 1⟩,
  ⟨library math name!"BigMul" [ulong, ulong, .byref ulong] ulong,
    [.scalar (.i64 3), .scalar (.i64 5), first], [2], 1⟩,
  ⟨library binary name!"TryReadUInt32LittleEndian" [readOnlyBytes, .byref uint] boolean,
    [bytes 4 false, first], [1], 1⟩,
  ⟨library marshal name!"TryRead" [readOnlyBytes, .byref uint] boolean [uint],
    [bytes 2 false, first], [1], 1⟩,
  -- Parameters and receivers read through a reference
  writeValue name!"Write" false 4, writeValue name!"TryWrite" true 8,
  ⟨library uint name!"CompareTo" [uint] int (hasThis := true), [first, number 5], [0], 1⟩,
  ⟨library nullable name!"get_HasValue" [] boolean (hasThis := true), [first], [0], 1⟩,
  ⟨library nullable name!"GetValueOrDefault" [] uint (hasThis := true), [first], [0], 1⟩,
  ⟨library nullable name!"GetValueOrDefault" [uint] uint (hasThis := true),
    [first, number 5], [0], 1⟩,
  ⟨library nullable name!".ctor" [uint] .void (hasThis := true), [first, number 5], [0], 0⟩]

/-- `try { access } catch (caught) { return 7; } return 0;` -/
private def protectedAccess (caught : TypeExpr) (access : Access) : Method :=
  let code := (List.range access.operands.length).map .ldarg ++
    access.operation :: List.replicate access.results .pop
  let handler := code.length + 1
  { code := code ++ [.leave (handler + 2), .pop, .leave (handler + 4), .ldc_i4 0, .ret,
      .ldc_i4 7, .ret]
    locals := [], returnsValue := true
    handlers := [⟨0, handler, handler, handler + 2, .catch caught⟩] }

/-- `local = 0; try { try { access } finally { local = 1; } } catch (caught) { } return local;` -/
private def cleanedAccess (caught : TypeExpr) (access : Access) : Method :=
  let code := (List.range access.operands.length).map .ldarg ++
    access.operation :: List.replicate access.results .pop
  let cleanup := code.length + 1
  { code := code ++ [.leave (cleanup + 6), .ldc_i4 1, .stloc 0, .endfinally, .nop, .pop,
      .leave (cleanup + 6), .ldloc 0, .ret]
    locals := [.i32 0], localKinds := [.word32], returnsValue := true
    handlers := [⟨0, cleanup, cleanup, cleanup + 3, .finally⟩,
      ⟨0, cleanup + 4, cleanup + 4, cleanup + 6, .catch caught⟩] }

/-- What `method` returns for the operands of `access`, or the fault, location and exception it
    stops with. -/
private def run (method : Access → Method) (access : Access) :
    Except (LocatedFault × Option RaisedException) (List Safety.Value) :=
  match invokeWithFaultState [method access] 64 0 access.operands memory with
  | .ok result => .ok result.2
  | .error state => .error (state.location, state.raised)

/-- `access` with each of its addresses null in turn. -/
private def Access.atNull (access : Access) : List Access :=
  access.addresses.map fun address =>
    { access with operands := access.operands.set address null }

/-- Whether a run returned `value`. -/
private def returns (value : W32)
    (result : Except (LocatedFault × Option RaisedException) (List Safety.Value)) : Bool :=
  match result with
  | .ok values => values == [number value]
  | .error _ => false

/-- Whether a run stopped at the operation of `access` with the null dereference fault and the
    exception the CLR throws for it. -/
private def leavesAsNullReference (access : Access)
    (result : Except (LocatedFault × Option RaisedException) (List Safety.Value)) : Bool :=
  match result with
  | .error (⟨0, pc, .memory .nullDereference .null _⟩, some (.runtime .nullReference)) =>
    pc == access.operands.length
  | _ => false

/-- Whether a run stopped at a fault for which the model names no exception. -/
private def inconclusive
    (result : Except (LocatedFault × Option RaisedException) (List Safety.Value)) : Bool :=
  result matches .error (⟨0, _, .unsupported _⟩, _)

/-- No access faults on its own operands, and each enters a catch of `NullReferenceException` or
    of a base when an address is null. -/
theorem null_access_caught :
    (accesses.all fun access => returns 0 (run (protectedAccess nullReference) access)) = true ∧
    ((accesses.flatMap Access.atNull).all fun access =>
      [nullReference, systemException, exception].all fun caught =>
        returns 7 (run (protectedAccess caught) access)) = true := by
  exact ⟨by cil_kernel_rfl, by cil_kernel_rfl⟩
#print axioms null_access_caught

/-- A catch of an arithmetic exception lets the null access leave the method at the instruction
    that made it. -/
theorem null_access_uncaught :
    ((accesses.flatMap Access.atNull).all fun access =>
      leavesAsNullReference access (run (protectedAccess arithmetic) access)) = true := by
  cil_kernel_rfl
#print axioms null_access_uncaught

/-- The finally handler around a null access runs before an outer catch receives the exception, and
    before the exception leaves the method. -/
theorem null_access_finally :
    ((accesses.flatMap Access.atNull).all fun access =>
      returns 1 (run (cleanedAccess nullReference) access) &&
      leavesAsNullReference access (run (cleanedAccess invalidOperation) access)) = true := by
  cil_kernel_rfl
#print axioms null_access_finally

/-- A load through a null read-only reference enters the catch, and so does `Nullable<T>.Value`,
    which reads the presence flag before it can report a missing value. -/
theorem null_read_caught :
    run (protectedAccess nullReference) ⟨.ldind .i4, [.readOnlyReference .null], [0], 1⟩ =
      .ok [number 7] ∧
    run (protectedAccess nullReference)
      ⟨library nullable name!"get_Value" [] uint (hasThis := true), [null], [0], 1⟩ =
      .ok [number 7] := by
  exact ⟨by cil_kernel_rfl, by cil_kernel_rfl⟩
#print axioms null_read_caught

/-- A block of no bytes and a `TryWrite` into too short a span access nothing. A `Write` into such
    a span throws another exception before it reads its source, which the model does not catch. -/
theorem nothing_accessed :
    (([copyBlock name!"CopyBlock" 0, initBlock name!"InitBlock" 0,
        ⟨.cpblk 1, [first, second, number 0], [0, 1], 0⟩,
        ⟨.initblk 1, [first, number 5, number 0], [0], 0⟩,
        writeValue name!"TryWrite" true 3].flatMap Access.atNull).all fun access =>
      returns 0 (run (protectedAccess nullReference) access)) = true ∧
    ((writeValue name!"Write" false 3).atNull.all fun access =>
      inconclusive (run (protectedAccess nullReference) access)) = true := by
  exact ⟨by cil_kernel_rfl, by cil_kernel_rfl⟩
#print axioms nothing_accessed

/-- `Unsafe.ByteOffset` on bytes. -/
private def byteOffset : Instruction :=
  library unsafeOwner name!"ByteOffset" [.byref byte, .byref byte] (.primitive .intPtr) [byte]

/-- The distance between two byte references, outside any protected range. -/
private def distance : Method :=
  { code := [.ldarg 0, .ldarg 1, byteOffset, .ret], locals := [], returnsValue := true }

/-- The CLR subtracts two null pointers, adds to one and makes a span over one without an
    exception, where the model has a null dereference fault. A protected range is then
    inconclusive, as it is for a vector store at a nonzero offset from null, a store through a null
    read-only reference and an access outside an allocation. -/
theorem other_memory_faults_inconclusive :
    outcome [distance] [null, null] = .error ⟨0, 2, .memory .nullDereference .null 0⟩ ∧
    ([⟨byteOffset, [null, null], [], 1⟩, ⟨.sub, [null, null], [], 1⟩,
      ⟨library unsafeOwner name!"Add" [.byref byte, int] (.byref byte) [byte],
        [null, number 4], [], 1⟩,
      ⟨library marshal name!"CreateSpan" [.byref byte, int] writableBytes [byte],
        [null, number 4], [], 1⟩,
      { storeAt 1 with operands := (storeAt 1).operands.set 1 null },
      ⟨.stind .i4, [.readOnlyReference .null, number 5], [0], 0⟩,
      ⟨.ldind .i4, [.reference (.address ⟨0, 8⟩)], [0], 1⟩].all fun access =>
      inconclusive (run (protectedAccess exception) access)) = true := by
  exact ⟨by cil_kernel_rfl, by cil_kernel_rfl⟩
#print axioms other_memory_faults_inconclusive

/-- `try { try { operation; } finally { local = 1; } } catch (caught) { } return local;` -/
private def cleaned (operation : Instruction) (caught : TypeExpr) : Method :=
  { code := [.ldarg 0, .ldarg 1, operation, .pop, .leave 11, .ldc_i4 1, .stloc 0, .endfinally,
      .nop, .pop, .leave 11, .ldloc 0, .ret]
    locals := [.i32 0], localKinds := [.word32], returnsValue := true
    handlers := [⟨0, 5, 5, 8, .finally⟩, ⟨0, 9, 9, 11, .catch caught⟩] }

/-- The finally handler runs before the outer catch receives the fault it raised again. -/
theorem finally_then_caught :
    outcome [cleaned .div divideByZero] [number 5, number 0] = .ok [number 1] ∧
    outcome [cleaned .add_ovf arithmetic] [minimum, number 0xffffffff] = .ok [number 1] := by
  exact ⟨by cil_kernel_rfl, by cil_kernel_rfl⟩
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
      some (⟨0, 2, .arithmetic .overflow⟩, some (.runtime .overflow)) := by
  exact ⟨by cil_kernel_rfl, by cil_kernel_rfl⟩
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

/-- The catch receives a fresh object before throwing it again in the same run. -/
theorem catch_entry_visited :
    let start := Tests.caller.enterActivation
    let frame : Frame := ⟨1, [], [], 0, []⟩
    let stack := [number 0, number 5]
    let received := ((allocateFaultException start .divideByZero).toOption.map Prod.snd).getD start
    received.nextIdentity = start.nextIdentity + 1 ∧
      Safety.run [handled [.throw]] 2 0 2 [] frame stack start =
        .error ⟨0, 8, .thrown .divideByZero⟩ ∧
      RunVisits [handled [.throw]] 2 0 2 [] frame stack start received := by
  intro start frame stack received
  refine ⟨by dsimp only [received, start]; cil_kernel_rfl, ?_, ?_⟩
  · dsimp only [start, frame, stack]
    cil_kernel_rfl
  refine RunVisits.caught (body := handled [.throw]) (op := .div)
    (fault := .arithmetic .divideByZero) (target := 8)
    (values := [.object (.address ⟨start.nextIdentity, 0⟩)]) (resumed := frame)
    rfl rfl ?_ ?_ .initial
  · dsimp only [stack]
    cil_kernel_rfl
  · dsimp only [received, start, frame, stack]
    cil_kernel_rfl
#print axioms catch_entry_visited

/-- A failing call crosses an empty finally before the outer catch takes its exception. -/
private def protectedCall : Method :=
  { code := [.ldarg 0, .ldarg 1, .call (Tests.callee 2), .pop, .leave 8, .endfinally,
      .pop, .leave 8, .ldc_i4 0, .ret]
    links := [(2, .direct 1)], locals := [], returnsValue := true
    handlers := [⟨0, 5, 5, 6, .finally⟩, ⟨0, 6, 6, 8, .catch divideByZero⟩] }

/-- The divider's local is live at entry and expired at the caller's finally. Its pending
    exception allocates an object only when `endfinally` transfers control to the catch. -/
theorem child_unwind_visited :
    let child := { divider with locals := [.i32 0], localKinds := [.word32] }
    let program : Program := [protectedCall, child]
    let args := [number 5, number 0]
    let frame : Frame := ⟨1, [], [], 0, []⟩
    let start := Tests.caller.enterActivation
    let entered := (enterFrame child args start).toOption.getD (frame, start)
    let unwound := leaveFrame entered.1 entered.2
    let received := ((allocateFaultException unwound .divideByZero).toOption.map Prod.snd).getD
      unwound
    let visits := RunVisits program 4 0 2 args frame [number 0, number 5] start
    let home := start.nextIdentity + 1
    (entered.1.owned, (entered.2.allocations home).map Allocation.live,
      (unwound.allocations home).map Allocation.live, unwound.nextIdentity,
      received.nextIdentity) = ([home], some true, some false, home + 1, home + 2) ∧
      visits unwound ∧ visits received := by
  intro child program args frame start entered unwound received visits home
  let fault : LocatedFault := ⟨1, 2, .arithmetic .divideByZero⟩
  let state : FaultState := ⟨fault, entered.2, unwound, some (.runtime .divideByZero)⟩
  let pending := { frame with resumptions := [(0, .raise fault none)] }
  have failed : runFaulting (program[·]?) 3 1 0 args entered.1 [] entered.2 = .error state := by
    dsimp only [state, fault, unwound, entered, program, child, args, frame, start]
    cil_kernel_rfl
  have trace := runFaulting_trace program 3 1 0 args entered.1 [] entered.2
  rw [failed] at trace
  have visit (observed : Safety.Memory)
      (later : RunVisits program 3 0 5 args pending [] unwound observed) : visits observed := by
    refine RunVisits.callCaught (body := protectedCall) (op := .call (Tests.callee 2))
      (rest := []) (updated := start) rfl rfl ?_ rfl ?_ trace ?_ later
    · dsimp only [args, frame, start]
      cil_kernel_rfl
    · dsimp only [entered, child, args, frame, start]
      cil_kernel_rfl
    · dsimp only [pending, state, fault, frame]
      cil_kernel_rfl
  refine ⟨?_, visit _ .initial, visit _ ?_⟩
  · dsimp only [home, received, unwound, entered, child, args, frame, start]
    cil_kernel_rfl
  refine RunVisits.raiseCaught (body := protectedCall) (op := .endfinally)
    (location := fault) (object := none) (raisedFrame := frame) (updated := unwound)
    (target := 6) (values := [.object (.address ⟨unwound.nextIdentity, 0⟩)]) (resumed := frame)
    rfl rfl ?_ ?_ .initial
  · dsimp only [pending, frame, fault]
    cil_kernel_rfl
  · dsimp only [received, unwound, entered, child, args, frame, start, fault]
    cil_kernel_rfl
#print axioms child_unwind_visited

/-- The checked increment in `Examples.CheckedConstructor(ulong)` overflows before writing
    the struct's one field. The caller owns the temporary through its catch and expires it on
    return. -/
theorem constructor_catch_visited :
    let body : Method := {
      code := [.ldarg 0, .newobj (.arity 1), .pop, .leave 6, .pop, .leave 6, .ret]
      handlers := [⟨0, 4, 4, 6, .catch overflow⟩]
      links := [(1, .aggregate 1 8)], locals := [], returnsValue := false }
    let child : Method := {
      code := [.ldarg 0, .ldarg 1, .ldc_i8 1, .add_ovf_un, .stind .i8, .ret]
      locals := [], returnsValue := false }
    let value := Safety.Value.scalar (.i64 0xffffffffffffffff)
    let frame : Frame := ⟨1, [], [], 0, []⟩
    let start := Tests.caller.enterActivation
    let prepared := ((constructAggregate 1 1 8 frame [value] start).toOption.map
      FrameAction.memory).getD start
    let received := ((allocateFaultException prepared.enterActivation .overflow).toOption.map
      Prod.snd).getD start
    let resumed := { frame with owned := [start.nextIdentity] }
    let final := leaveFrame resumed received
    ((received.allocations start.nextIdentity).map Allocation.live,
      (final.allocations start.nextIdentity).map Allocation.live) = (some true, some false) ∧
      Safety.run [body, child] 6 0 1 [value] frame [value] start = .ok (final, []) ∧
      RunVisits [body, child] 6 0 1 [value] frame [value] start received := by
  intro body child value frame start prepared received resumed final
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [final, resumed, received, prepared, start, frame, value]
    cil_kernel_rfl
  · dsimp only [final, resumed, received, prepared, start, frame, value, child, body]
    cil_kernel_rfl
  let temporary : Reference := ⟨start.nextIdentity, 0⟩
  let arguments := [Safety.Value.reference (.address temporary), value]
  let callee : Frame := ⟨prepared.nextIdentity, [], [], 0, []⟩
  let memory := prepared.enterActivation
  let state : FaultState :=
    ⟨⟨1, 3, .arithmetic .overflow⟩, memory, memory, some (.runtime .overflow)⟩
  have failed : runFaulting ([body, child][·]?) 5 1 0 arguments callee [] memory =
      .error state := by
    dsimp only [state, memory, callee, arguments, temporary, prepared, start, frame, value, child]
    cil_kernel_rfl
  have trace := runFaulting_trace [body, child] 5 1 0 arguments callee [] memory
  rw [failed] at trace
  refine RunVisits.constructCaught (body := body) (op := .newobj (.arity 1)) (rest := [])
    (nextFrame := resumed) (temporary := temporary) (kind := .aggregate 8) (updated := prepared)
    (target := 4) (values := [.object (.address ⟨memory.nextIdentity, 0⟩)]) (resumed := resumed)
    rfl rfl ?_ rfl ?_ trace ?_ .initial
  · dsimp only [arguments, temporary, resumed, prepared, start, frame, value, body]
    cil_kernel_rfl
  · dsimp only [child, callee, memory]
    cil_kernel_rfl
  · dsimp only [state, memory, received, prepared, resumed, start, frame, value, body]
    cil_kernel_rfl
#print axioms constructor_catch_visited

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

/-- The library entry calls its divider, writes 1 in its finally handler and returns the
    local if the catch matches. -/
private def divisionLibrary (caught : TypeExpr) : Library :=
  { entry := { cleaned (.call (Tests.callee 2)) caught with links := [(2, .direct 1)] }
    helpers := [divider] }

/-- The linked entry is at 1 and the helper at 2. A matched fault returns the cleanup's value.
    An unmatched one leaves the caller at the relocated helper's division. -/
theorem linked_division :
    let run := fun caught =>
      (invoke (link [reader] [divisionLibrary caught]) 32 1 [number 5, number 0] Tests.caller).map
        Prod.snd
    run divideByZero = .ok [number 1] ∧
    run invalidOperation = .error ⟨2, 2, .arithmetic .divideByZero⟩ := by
  have moved (caught : TypeExpr) :=
    invoke_relocate (Closed.of_check rfl)
      (link_relocates [reader] [divisionLibrary caught] (j := 0) (Nat.zero_lt_succ 0))
      32 0 [number 5, number 0] Tests.caller (Nat.zero_lt_succ 1)
  constructor
  · exact (congrArg (Except.map Prod.snd) (moved divideByZero)).trans (by cil_kernel_rfl)
  · exact (congrArg (Except.map Prod.snd) (moved invalidOperation)).trans (by cil_kernel_rfl)

#print axioms linked_division

/-- After recovery, `run_success_visits` gives a final observation for the run that
    returned the value written during cleanup. -/
theorem cleanup_return_visited :
    let entry := (divisionLibrary divideByZero).entry
    let args := [number 5, number 0]
    let start := (enterFrame entry args Tests.caller).toOption.getD
      (⟨1, [], [], 0, []⟩, Tests.caller)
    ∃ final, Safety.run [entry, divider] 32 0 0 args start.1 [] start.2 = .ok (final, [number 1]) ∧
      RunVisits [entry, divider] 32 0 0 args start.1 [] start.2 final := by
  intro entry args start
  have returned :
      (Safety.run [entry, divider] 32 0 0 args start.1 [] start.2).map Prod.snd =
        .ok [number 1] := by
    dsimp only [start, args, entry]
    cil_kernel_rfl
  cases result : Safety.run [entry, divider] 32 0 0 args start.1 [] start.2 with
  | error fault => rw [result] at returned; cases returned
  | ok pair =>
    obtain ⟨final, values⟩ := pair
    rw [result] at returned
    cases returned
    exact ⟨final, rfl, run_success_visits _ _ _ _ _ _ _ _ _ _ result⟩
#print axioms cleanup_return_visited

/-- Resuming in the middle of cleanup moves a pending callee fault. Leaving its old index
    in the frame would report method 1, the linked caller. -/
theorem pending_raise_relocated :
    let lib := divisionLibrary invalidOperation
    let moved := linkSlot [reader] [lib] 0
    let pending : Frame := ⟨1, [], [], 0, [(0, .raise ⟨1, 2, .arithmetic .divideByZero⟩ none)]⟩
    Safety.run (link [reader] [lib]) 1 1 7 [] (pending.relocate moved) [] Tests.caller =
      .error ⟨2, 2, .arithmetic .divideByZero⟩ ∧
    Safety.run (link [reader] [lib]) 1 1 7 [] pending [] Tests.caller =
      .error ⟨1, 2, .arithmetic .divideByZero⟩ := by
  intro lib moved pending
  constructor
  · exact (run_relocate (Closed.of_check rfl)
      (link_relocates [reader] [lib] (j := 0) (Nat.zero_lt_succ 0))
      1 0 7 [] pending [] Tests.caller
      (Nat.zero_lt_succ 1)).trans (by dsimp only [lib, pending]; cil_kernel_rfl)
  · dsimp only [lib, pending]
    cil_kernel_rfl

#print axioms pending_raise_relocated

/-- Equivalent outcomes agree on the located fault or the returned values. -/
private theorem result_agrees
    {left right : Except LocatedFault (Safety.Memory × List Safety.Value)}
    (same : ResultEquivalent MemoryFirstEquivalent left right) :
    left.map Prod.snd = right.map Prod.snd := by
  cases same with
  | error => rfl
  | ok pair => exact congrArg Except.ok pair.2
#print axioms result_agrees

/-- Duplicating a view changes neither a caught division result nor a fault after cleanup. -/
theorem equivalent_handler_invocations :
    let memory := { Tests.caller with views := Tests.caller.views ++ Tests.caller.views }
    let run := fun caught =>
      (invoke (link [reader] [divisionLibrary caught]) 32 1 [number 5, number 0] memory).map
        Prod.snd
    run divideByZero = .ok [number 1] ∧
    run invalidOperation = .error ⟨2, 2, .arithmetic .divideByZero⟩ ∧
    Tests.caller.views.length < memory.views.length := by
  intro memory run
  have same : Tests.caller.Equivalent memory := by
    refine ⟨rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    intro writing reference
    simp only [permitted, memory, List.any_append, Bool.or_self]
  have agrees (caught : TypeExpr) := result_agrees (same.invoke
    (link [reader] [divisionLibrary caught]) 32 1 [number 5, number 0])
  exact ⟨(agrees divideByZero).symm.trans linked_division.1,
    (agrees invalidOperation).symm.trans linked_division.2, by decide⟩
#print axioms equivalent_handler_invocations

/-- Either store representation lets endfinally raise the pending callee fault again. -/
theorem pending_fault_after_write :
    let program := link [reader] [divisionLibrary invalidOperation]
    let pending : Frame := ⟨1, [], [], 0, [(0, .raise ⟨2, 2, .arithmetic .divideByZero⟩ none)]⟩
    let locate := fun fault => LocatedFault.mk 0 0 (.memory fault (.address ⟨0, 0⟩) 1)
    let resume := Safety.run program 1 1 7 [] pending []
    let reused := write Tests.caller ⟨0, 0⟩ [1] 1
    let prepended := writeAlwaysPrepend Tests.caller ⟨0, 0⟩ [1] 1
    let result := fun written : Checked Safety.Memory =>
      ((written.mapError locate).bind resume).map Prod.snd
    reused.map (·.views.length) = .ok 1 ∧ prepended.map (·.views.length) = .ok 2 ∧
    result reused = .error ⟨2, 2, .arithmetic .divideByZero⟩ ∧
    result prepended = result reused := by
  intro program pending locate resume reused prepended result
  refine ⟨rfl, rfl, ?_, (result_agrees
    (write_run_equivalent Tests.caller ⟨0, 0⟩ [1] 1 locate program 1 1 7 [] pending [])).symm⟩
  dsimp only [result, reused, resume, program, pending, locate]
  cil_kernel_rfl
#print axioms pending_fault_after_write

end Tests.FaultHandlers
