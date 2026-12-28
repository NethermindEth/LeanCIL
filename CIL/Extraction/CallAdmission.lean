import CIL.Extraction.RuntimeModels

/-!
# Call-site admission

Managed links, builtin runtime models and consumer-declared external calls have distinct
claims. An effect binding admits an exact operand or interprets its existing import slot;
it supplies no runtime guarantee.
-/

namespace CIL.Extraction

/-- The source of a call site's admission, not a guarantee about its runtime implementation. -/
inductive SiteClaim where
  | link
  | model
  | external
  | refused
  deriving DecidableEq, Repr

/-- A binding selects one dispatch shape and either an unlinked call or its designated import. -/
def _root_.CIL.EffectBinding.matches (binding : EffectBinding) (opcode : CallOpcode)
    (method : MethodRef) (link : Option Link) : Bool :=
  binding.method == method && opcode == (if method.hasThis then .callvirt else .call) &&
    match binding.target, link with
    | none, none => true
    | some expected, some (.direct actual) => expected == actual
    | _, _ => false

/-- An effect retains the complete signature and a raw external or imported operand. -/
def externalSite (calls : List EffectBinding) (raw : RawInstruction) : Bool :=
  match callOpcode? raw.opcode, raw.operand with
  | some opcode, .call site =>
    calls.any (fun binding => binding.matches opcode site.method none) &&
      site.method.genericArity == 0 &&
      site.method.methodArguments.isEmpty && site.declared == site.method.signature 0 &&
      (site.target matches .external _) &&
      site.parameterCount == site.method.parameters.length && site.ownerArgumentCount == 0 &&
      site.typeArguments.isEmpty && site.returnsValue == (site.method.returnType != .void)
  | _, _ => false

/-- Managed links and builtin model claims precede separately declared external calls. -/
def siteClaim (environment : LayoutEnvironment) (link : Option Link) (raw : RawInstruction)
    (claims : LayoutEnvironment → CallOpcode → MethodRef → Bool := runtimeModels.claims)
    (externalCalls : List EffectBinding := []) : SiteClaim :=
  if !methodTokenCall raw.opcode then .refused else
  match raw.operand with
  | .call site =>
    if link.isSome then .link
    else if (callOpcode? raw.opcode).any (fun op => claims environment op site.method) then .model
    else if externalSite externalCalls raw then .external
    else .refused
  | _ => .refused

/-- Effect-only calls remain distinct from builtin models and ordinary managed links. -/
def callAdmitted (body : Method) (site : CallOpcode × MethodRef) : Bool :=
  if body.externalCalls.isEmpty then callModelled body site else callModelled body site ||
    body.externalCalls.any (fun binding => binding.matches site.1 site.2 none)

end CIL.Extraction
