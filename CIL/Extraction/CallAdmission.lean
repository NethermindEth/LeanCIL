import CIL.Extraction.RuntimeModels

/-!
# Call-site admission

Managed links, builtin runtime models and consumer-declared external calls have distinct
claims. An external declaration admits an exact static operand; it supplies no semantics.
-/

namespace CIL.Extraction

/-- The source of a call site's admission, not a guarantee about its runtime implementation. -/
inductive SiteClaim where
  | link
  | model
  | external
  | refused
  deriving DecidableEq, Repr

/-- An external declaration retains the complete closed static signature and raw operand. -/
def externalSite (calls : List MethodRef) (raw : RawInstruction) : Bool :=
  match raw.operand with
  | .call site =>
    raw.opcode == 40 && calls.contains site.method &&
      !site.method.hasThis && site.method.genericArity == 0 &&
      site.method.methodArguments.isEmpty && site.declared == site.method.signature 0 &&
      (site.target matches .external _) &&
      site.parameterCount == site.method.parameters.length && site.ownerArgumentCount == 0 &&
      site.typeArguments.isEmpty && site.returnsValue == (site.method.returnType != .void)
  | _ => false

/-- Managed links and builtin model claims precede separately declared external calls. -/
def siteClaim (environment : LayoutEnvironment) (link : Option Link) (raw : RawInstruction)
    (claims : LayoutEnvironment → CallOpcode → MethodRef → Bool := runtimeModels.claims)
    (externalCalls : List MethodRef := []) : SiteClaim :=
  if !methodTokenCall raw.opcode then .refused else
  match raw.operand with
  | .call site =>
    if link.isSome then .link
    else if (callOpcode? raw.opcode).any (fun op => claims environment op site.method) then .model
    else if externalSite externalCalls raw then .external
    else .refused
  | _ => .refused

/-- Explicit declarations cover unlinked static calls without claiming a builtin model. -/
def callAdmitted (body : Method) (site : CallOpcode × MethodRef) : Bool :=
  if body.externalCalls.isEmpty then callModelled body site else callModelled body site ||
    site.1 == .call && body.externalCalls.contains site.2

end CIL.Extraction
