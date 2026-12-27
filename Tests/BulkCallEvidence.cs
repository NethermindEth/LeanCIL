partial class Program
{
    // Each checked example retains its call and obtains the expected memory operation from its model fact.
    static string BulkCallEvidence(int method, int pc, string operation) => $$"""

        namespace BulkEvidence
        open CIL CIL.Extraction Extracted
        /-- The retained call at this pc executes the specified memory operation on every stack. -/
        theorem call_step (args : List Safety.Value) (frame : Safety.Frame)
            (stack : List Safety.Value) (memory : Safety.Memory) :
            match method{{method}}.code[{{pc}}]? with
            | some (Instruction.call target prefixes) =>
              Safety.step method{{method}} (.call target prefixes) {{pc}} args frame stack memory =
                Safety.modelStep (some (.memory ({{operation}}))) method{{method}} {{pc}} frame stack memory
            | _ => False := by
          exact Safety.step_call_model method{{method}} {{pc}} args frame memory
            (prefixes := {}) rfl method{{method}}_model{{pc}} rfl stack
        #print axioms call_step
        /-- A live call binds the raw declaration and the exact prefix of the emitted instruction. A
            static call is forged as an instance call, since its declared convention is already 0. -/
        theorem call_operand :
            (match method{{method}}Closed.code[{{pc}}]? with
            | some raw => match raw.operand with
              | .call site =>
                let agrees := fun operand emitted =>
                  runtimeCatalog.siteAgrees environment profile operand emitted none true
                let convention := if site.declared.convention == 0 then 0x20 else 0
                let forged := { raw with operand := .call { site with declared.convention := convention } }
                let call := Instruction.call site.method {}
                agrees raw call && !agrees forged call && !agrees raw (.call site.method { tail := true })
              | _ => false
            | none => false) = true := by decide +kernel
        #print axioms call_operand
        end BulkEvidence

        """;
}
