import Tests.Support
import CIL.Safety.LoopScaffold

/-!
# Finally steps

Hand-written methods with a `try`/`finally` around a local store. A `leave` out of the protected
range enters the finally handler, recording where to resume, and the handler's `endfinally`
resumes the leave or raises a recorded exception again. The stepping tactics take both
instructions, so the loop tactics walk the normal path to the return of the value the handler
stored.
-/

namespace Tests.FinallySteps

open CIL.Safety

/-- The clause of the methods below: `try` over pcs 0 to 3, `finally` over pcs 4 to 6. -/
def guarded : CIL.ExceptionClause :=
  { tryStart := 0, tryEnd := 4, handlerStart := 4, handlerEnd := 7, kind := .finally }

/-- `try { local = 1; } finally { local = 2; } return local;` -/
@[cil_code] def normal : CIL.Method := {
  code := [.ldc_i4 1, .stloc 0, .nop, .leave 7, .ldc_i4 2, .stloc 0, .endfinally, .ldloc 0, .ret]
  locals := [.i32 0], localKinds := [.word32], returnsValue := true, handlers := [guarded] }

/-- `try { local = 1; throw new InvalidOperationException(); } finally { local = 2; }` -/
@[cil_code] def direct : CIL.Method := {
  code := [.ldc_i4 1, .stloc 0, .throw (some .invalidOperation), .leave 7, .ldc_i4 2, .stloc 0,
    .endfinally, .ret]
  locals := [.i32 0], localKinds := [.word32], returnsValue := false, handlers := [guarded] }

/-- The program of `normal`. -/
@[cil_code] def program : CIL.Program := [normal]

bind_entry normalEntry (memory : Memory) (wellFormed : memory.WellFormed) := normal
  with [] from memory allocating wellFormed

/-- A `leave` out of the protected range enters the finally handler, recording where to resume. -/
theorem leave_enters (frame : Frame) (memory : Memory) :
    step normal (.leave 7) 3 [] frame [.scalar (.i32 1)] memory =
      .ok (.next 4 [] { frame with resumptions := (0, .leave 7) :: frame.resumptions }
        memory) := by
  cil_checked_step []
#print axioms leave_enters

/-- A `leave` inside the protected range reaches its target directly. -/
theorem leave_within (frame : Frame) (memory : Memory) :
    step normal (.leave 3) 2 [] frame [] memory = .ok (.next 3 [] frame memory) := by
  cil_checked_step []
#print axioms leave_within

/-- The handler's `endfinally` resumes the recorded leave at its target. -/
theorem endfinally_resumes (frame : Frame) (memory : Memory) :
    step normal .endfinally 6 []
      { frame with resumptions := (0, .leave 7) :: frame.resumptions } [] memory =
      .ok (.next 7 [] frame memory) := by
  cil_checked_step []
#print axioms endfinally_resumes

/-- The handler's `endfinally` raises a recorded exception again. -/
theorem endfinally_raises (frame : Frame) (memory : Memory) (location : LocatedFault)
    (object : Option Reference) :
    step direct .endfinally 6 []
      { frame with resumptions := (0, .raise location object) :: frame.resumptions } [] memory =
      .ok (.raise location object frame memory) := by
  cil_checked_step []
#print axioms endfinally_raises

/-- The `leave` runs the finally handler first, whose store is the value returned; the caller's
    memory is kept. -/
theorem normal_returns (memory : Memory) (wellFormed : memory.WellFormed) :
    ∃ fuel final, invoke program fuel 0 [] memory = .ok (final, [.scalar (.i32 2)]) ∧
      Confined [] memory final := by
  obtain ⟨home, entered, enter⟩ := normalEntry.checked memory wellFormed
  have walked : LoopTerminates program 0 []
      (fun final values => values = [.scalar (.i32 2)] ∧ Confined [] memory final)
      ⟨0, normalEntry.frame memory home, [], entered⟩ := by
    cil_loop_finish
  obtain ⟨fuel, ⟨final, values⟩, executed, rfl, confined⟩ := walked
  exact ⟨fuel, final, invoke_of_run rfl rfl enter.setup executed, confined⟩
#print axioms normal_returns

end Tests.FinallySteps
