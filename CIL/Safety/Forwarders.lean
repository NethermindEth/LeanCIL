import CIL.Safety.MethodContract
import CIL.Safety.ReturnArity
import CIL.Safety.ReturnReferences
import CIL.Safety.UnknownHomes
import CIL.Safety.ReturnMemory
import CIL.Safety.FrameProgress
import CIL.Safety.WordMemory
import CIL.Safety.NumericLocals

/-!
# Forwarder contracts

A forwarder loads some of its arguments, calls another method with them and returns that
method's result: overload forwarders and instance-to-static wrappers compile to
`ldarg*; call callee; ret`. `MethodContract.Holds.forward` gives such a method the callee's
contract with the forwarder's own argument encoding, from the callee's `Holds` and premises
that the arguments and the returned value pass through unchanged; the loads are data
(`loads`: the argument indices, each read as the forwarder's declared signature says), so no
forwarder body is stepped by hand. Its frame allocates nothing, so the
callee's precondition, footprint and postcondition carry over verbatim.

`MethodContract.Holds.forward_out` covers `ldarg*; ldloca 0; call callee; ret`, which also
passes a fresh local as an out argument and drops it. `MethodContract.Holds.forward_out_return`
covers `ldarg*; ldloca 0; call callee; ldloc 0; ret`, where the void callee fills that local
and the forwarder loads and returns it (the shape compiled from C# operators over `out`
helpers). In both forms the local may be uninitialized or zero-initialized, as the extractor
emits it without or with `InitLocals`. The callee then runs in the memory after frame entry
and its result is read after the local expires, so the forwarder's contract is related to the
callee's by premises over those two memories.
-/

namespace CIL.Safety

/-- Values preserved by the method's return storage: any values without narrowing,
    and a single i32 already in range for narrow storage. -/
def ReturnsUnchanged : Option CIL.NarrowKind → List Value → Prop
  | none, _ => True
  | some kind, values => ∃ bits, values = [.scalar (.i32 bits)] ∧ kind.extend bits = bits

/-- `body`'s `.ldarg index` pushes `value` unchanged: the argument is read without a home,
    and either without narrowing or as an i32 already in the declared narrow range. -/
def LoadsUnchanged (body : CIL.Method) (index : Nat) (value : Value) : Prop :=
  match body.argumentAccess index with
  | .value none => True
  | .value (some kind) => ∃ bits, value = .scalar (.i32 bits) ∧ kind.extend bits = bits
  | .home _ => False

/-- An argument read without a home or narrowing pushes any value unchanged. -/
theorem LoadsUnchanged.plain {body : CIL.Method} {index : Nat} {value : Value}
    (access : body.argumentAccess index = .value none) : LoadsUnchanged body index value := by
  simp only [LoadsUnchanged, access]

#print axioms LoadsUnchanged.plain

/-- An argument read narrowed pushes an i32 already in the narrow range unchanged. -/
theorem LoadsUnchanged.narrow {body : CIL.Method} {index : Nat} {kind : CIL.NarrowKind}
    {bits : CIL.W32} (access : body.argumentAccess index = .value (some kind))
    (same : kind.extend bits = bits) : LoadsUnchanged body index (.scalar (.i32 bits)) := by
  simp only [LoadsUnchanged, access]
  exact ⟨bits, rfl, same⟩

#print axioms LoadsUnchanged.narrow

/-- Arguments that `body` reads without a home or narrowing, as for parameters wider than 16
    bits, push every value unchanged. -/
theorem plainLoads_unchanged {body : CIL.Method} {indices : List Nat}
    (plain : ∀ index ∈ indices, body.argumentAccess index = .value none) (values : List Value) :
    ∀ pair ∈ indices.zip values, LoadsUnchanged body pair.1 pair.2 :=
  fun pair member => .plain (plain pair.1 (List.of_mem_zip member).1)

#print axioms plainLoads_unchanged

/-- The body that loads the arguments at `loads` in order, calls `method` with them and
    returns its result through `ret`. -/
def forwarderCode (loads : List Nat) (method : CIL.Extraction.MethodRef) : List CIL.Instruction :=
  loads.map .ldarg ++ [.call method {}, .ret]

/-- `body` forwards the arguments it loads by `loads` to `method`, linked to `callee`, whose
    body is `calleeBody`, from a frame that allocates nothing, and declares the callee's return
    arity and return storage `narrow`. -/
structure Forwards (body calleeBody : CIL.Method) (loads : List Nat)
    (method : CIL.Extraction.MethodRef) (callee : Nat) (narrow : Option CIL.NarrowKind) :
    Prop where
  code : body.code = forwarderCode loads method
  arity : method.argumentCount = loads.length
  linked : body.linkAt loads.length = some (.direct callee)
  locals : body.locals = []
  localKinds : body.localKinds = []
  parameterHomes : body.parameterHomes = []
  returnsValue : body.returnsValue = calleeBody.returnsValue
  returnNarrow : body.returnNarrow = narrow

/-- A forwarding contract with the supplied argument encoding and result postcondition. -/
def MethodContract.withArgs {Input Output : Type} (contract : MethodContract Input Output)
    (args : Input → List Value)
    (post : Input → Memory → Memory → Output → Prop := contract.post) :
    MethodContract Input Output :=
  { contract with args, post }

/-- A forwarder issues its activation identity and owns no byte storage. -/
theorem Forwards.enterFrame {body calleeBody : CIL.Method}
    {loads : List Nat} {method : CIL.Extraction.MethodRef} {callee : Nat}
    {narrow : Option CIL.NarrowKind}
    (forwards : Forwards body calleeBody loads method callee narrow)
    (args : List Value) (memory : Memory) :
    CIL.Safety.enterFrame body args memory =
      .ok (⟨memory.nextIdentity, [], [], 0, []⟩, memory.enterActivation) := by
  have noLocals : makeSelectedLocals memory.nextIdentity body.opaqueVectorLocals [] []
      memory.enterActivation = .ok ([], [], memory.enterActivation) := by
    unfold makeSelectedLocals
    split
    · rfl
    · simp only [makeSelectedLocalsFrom]
  simp only [CIL.Safety.enterFrame, forwards.localKinds, forwards.locals,
    forwards.parameterHomes, noLocals, makeParameterHomes, Bind.bind,
    Except.bind, Pure.pure, Except.pure, List.map_nil, List.append_nil]

#print axioms Forwards.enterFrame

/-- A load of a checked argument that the body's reading keeps pushes that argument. -/
theorem step_load_unchanged {body : CIL.Method} {index pc : Nat}
    {args stack : List Value} {frame : Frame}
    {memory : Memory} {value : Value} (present : args[index]? = some value)
    (checked : checkedValue memory value = .ok value)
    (unchanged : LoadsUnchanged body index value) :
    step body (.ldarg index) pc args frame stack memory =
      .ok (.next (pc + 1) (value :: stack) frame memory) := by
  unfold LoadsUnchanged at unchanged
  split at unchanged
  · rename_i access
    simp only [step_ldarg_eq, loadArgument, access, present, checked, Bind.bind, Except.bind,
      Pure.pure, Except.pure]
  · rename_i kind access
    obtain ⟨bits, rfl, same⟩ := unchanged
    simp only [step_ldarg_eq, loadArgument, access, present, Value.hasUnspecified,
      CIL.Value.hasUnspecified, Bool.false_eq_true, ↓reduceIte, same, checked, Bind.bind,
      Except.bind, Pure.pure, Except.pure]
  · exact unchanged.elim

#print axioms step_load_unchanged

/-- Performing `loads` from `pc` on pushes `loaded` in order when each load keeps its
    argument; any continuation from the following pc composes. -/
theorem run_load_arguments {program : CIL.Program} {method : Nat} {body : CIL.Method}
    {args : List Value} {frame : Frame} {memory : Memory} {post : Memory → List Value → Prop}
    (found : program[method]? = some body) (valid : ValuesValid memory args)
    (free : ∀ value ∈ args, value.isHome = false) :
    ∀ (loads : List Nat) (pc : Nat) (stack loaded : List Value),
      (∀ position index, loads[position]? = some index →
        body.code[pc + position]? = some (.ldarg index)) →
      loads.map (fun index => args[index]?) = loaded.map some →
      (∀ pair ∈ loads.zip loaded, LoadsUnchanged body pair.1 pair.2) →
      (∃ fuel result returned,
        run program fuel method (pc + loads.length) args frame (loaded.reverse ++ stack)
          memory = .ok (result, returned) ∧ post result returned) →
      ∃ fuel result returned,
        run program fuel method pc args frame stack memory = .ok (result, returned) ∧
          post result returned := by
  intro loads
  induction loads with
  | nil =>
    intro pc stack loaded _ selected _ continuation
    cases loaded with
    | nil => simpa using continuation
    | cons _ _ => cases selected
  | cons load rest restLoads =>
    intro pc stack loaded fetched selected narrowed continuation
    cases loaded with
    | nil => cases selected
    | cons value values =>
      simp only [List.map_cons, List.cons.injEq] at selected
      obtain ⟨present, selected⟩ := selected
      have checked := checkedValue_of_valid memory value
        (valid value (List.mem_of_getElem? present)) (free value (List.mem_of_getElem? present))
      have stepped := step_load_unchanged (body := body) (pc := pc) (stack := stack)
        (frame := frame) present checked (narrowed (load, value) (by simp))
      refine run_next_exists post found (by simpa using fetched 0 load rfl) stepped ?_
      refine restLoads (pc + 1) (value :: stack) values
        (fun position other located => ?_) selected
        (fun pair member => narrowed pair (by simp [member])) ?_
      · simpa [Nat.add_assoc, Nat.add_comm 1 position] using
          fetched (position + 1) other located
      · simpa [Nat.add_assoc, Nat.add_comm 1 rest.length] using continuation

#print axioms run_load_arguments

/-- A call without `tail.` whose arguments are exactly the stack, valid and fully specified,
    passes them to the callee in push order and leaves an empty stack. -/
theorem step_call_loaded {body : CIL.Method} {method : CIL.Extraction.MethodRef}
    {prefixes : CIL.CallPrefixes} {callee pc : Nat} {args : List Value}
    {frame : Frame} {memory : Memory} {arguments : List Value}
    (plain : prefixes.tail = false) (arity : method.argumentCount = arguments.length)
    (linked : body.linkAt pc = some (.direct callee))
    (valid : ValuesValid memory arguments) (free : ∀ value ∈ arguments, value.isHome = false)
    (known : arguments.any Value.hasUnspecified = false) :
    step body (.call method prefixes) pc args frame arguments.reverse memory =
      .ok (.call callee arguments [] memory) := by
  have taken : arguments.reverse.take arguments.length = arguments.reverse :=
    List.take_of_length_le (by simp)
  have exposed : unspecifiedOperands arguments.length arguments.reverse = false := by
    rw [unspecifiedOperands, taken, List.any_reverse, known]
  have unobserved : unspecifiedOperands 0 arguments.reverse = false := rfl
  simp only [step, observerCount, observedCall, unobserved, arity, exposed, Bool.false_eq_true,
    ↓reduceIte, linked, plain, List.length_reverse, Nat.lt_irrefl, taken, List.reverse_reverse,
    callArguments_of_checked (frame := frame) (checkedValues_of_valid valid free), Bind.bind,
    Except.bind, Pure.pure, Except.pure]
  rw [List.drop_of_length_le (by simp)]

#print axioms step_call_loaded

/-- `ret` returns a callee's checked, fully specified result of the declared arity
    unchanged. -/
theorem step_return_unchanged {body : CIL.Method} {narrow : Option CIL.NarrowKind} {pc : Nat}
    {args : List Value} {frame : Frame} {memory : Memory} {values : List Value}
    (returnNarrow : body.returnNarrow = narrow)
    (arity : values.length = if body.returnsValue then 1 else 0)
    (known : values.any Value.hasUnspecified = false)
    (checked : values.mapM (checkedValue memory) = .ok values)
    (unchanged : ReturnsUnchanged narrow values) :
    step body (.ret) pc args frame values memory = .ok (.returned values memory) := by
  cases narrow with
  | none =>
    have hidden : unspecifiedOperands 1 values = false := by
      simp only [unspecifiedOperands, List.any_eq_false] at known ⊢
      exact fun value member => known value (List.mem_of_mem_take member)
    simp only [step_ret_eq, returnNarrow, returnFrom_none_eq, hidden, Bool.false_eq_true,
      ↓reduceIte,
      arity, checked,
      Bind.bind, Except.bind, Pure.pure, Except.pure]
  | some kind =>
    obtain ⟨bits, rfl, same⟩ := unchanged
    have returns : body.returnsValue = true := by
      cases returning : body.returnsValue <;> simp_all
    simp only [step_ret_eq, returnNarrow, unspecifiedOperands, List.take_succ_cons, List.take_zero,
      List.any_cons, List.any_nil, Value.hasUnspecified, CIL.Value.hasUnspecified,
      Bool.false_or, Bool.false_eq_true, ↓reduceIte, returnFrom_narrow_eq, returns, same]

#print axioms step_return_unchanged

/-- From a stack holding a callee's arguments in push order, `call callee; ret`
    returns what the callee's contract promises from the current memory, in the memory
    left once the frame expires. -/
theorem run_forward_call {Input Output : Type} {contract : MethodContract Input Output}
    {program : CIL.Program} {method callee pc : Nat} {body calleeBody : CIL.Method}
    {called : CIL.Extraction.MethodRef} {prefixes : CIL.CallPrefixes}
    {narrow : Option CIL.NarrowKind} {args : List Value} {frame : Frame} {memory : Memory}
    {input : Input} {post : Memory → List Value → Prop}
    (holds : contract.Holds program callee)
    (found : program[method]? = some body) (calleeFound : program[callee]? = some calleeBody)
    (callFetched : body.code[pc]? = some (.call called prefixes))
    (plain : prefixes.tail = false) (arity : called.argumentCount = (contract.args input).length)
    (callLinked : body.linkAt pc = some (.direct callee))
    (returnFetched : body.code[pc + 1]? = some (.ret))
    (returnsValue : body.returnsValue = calleeBody.returnsValue)
    (returnNarrow : body.returnNarrow = narrow)
    (unchanged : ∀ final out, contract.post input memory final out →
      ReturnsUnchanged narrow (contract.results out))
    (permitted : contract.pre input memory)
    (known : (contract.args input).any Value.hasUnspecified = false)
    (survives : ∀ final values, ValuesValid final values →
      contract.Returns input memory final values → ValuesValid (leaveFrame frame final) values)
    (continuation : ∀ final values, Confined (contract.footprint input) memory final →
      contract.Returns input memory final values → post (leaveFrame frame final) values) :
    ∃ fuel result returned,
      run program fuel method pc args frame (contract.args input).reverse memory =
        .ok (result, returned) ∧ post result returned := by
  obtain ⟨_, _, invoked, _, _⟩ := holds input memory permitted
  obtain ⟨_, _, _, _, _, calleeChecked, _, _⟩ := invoke_success_setup invoked
  have calleeValid : ValuesValid memory (contract.args input) := by
    obtain ⟨same, valid⟩ := checkedValues_valid _ _ _ calleeChecked
    exact same ▸ valid
  have calleeFree : ∀ value ∈ contract.args input, value.isHome = false := by
    have free := checkedValues_not_spanHome calleeChecked
    obtain ⟨same, _⟩ := checkedValues_valid _ _ _ calleeChecked
    rwa [same] at free
  refine run_call_of_contract holds input found callFetched
    (step_call_loaded plain arity callLinked calleeValid calleeFree known) rfl permitted ?_
  intro final out call
  obtain ⟨_, called⟩ := call.invoked
  have returns : contract.Returns input memory final (contract.results out) :=
    ⟨out, rfl, call.post⟩
  have arity : (contract.results out).length = if body.returnsValue then 1 else 0 := by
    obtain ⟨_, _, _, _, _, _, _, ran⟩ := invoke_success_setup called
    rw [returnsValue]
    exact run_return_length _ _ _ _ _ _ _ _ _ _ _ calleeFound ran
  have valid := invoke_result_valid _ _ _ _ _ _ _ called
  have free := invoke_result_not_spanHome _ _ _ _ _ _ _ called
  refine run_return_exists found returnFetched ?_
    (checkedValues_of_valid (survives final _ valid returns) free)
    (continuation final _ call.framed returns)
  rw [List.append_nil]
  exact step_return_unchanged returnNarrow arity (invoke_return_known called)
    (checkedValues_of_valid valid free)
    (unchanged final out call.post)

#print axioms run_forward_call

/-- Issuing an activation identity leaves the allocation underlying each argument unchanged. -/
theorem Value.Valid.enterActivation {memory : Memory} {value : Value} (valid : value.Valid memory) :
    value.Valid memory.enterActivation := by
  cases value <;> first | exact valid | (rename_i reference; cases reference <;> exact valid)
#print axioms Value.Valid.enterActivation

/-- A forwarder inherits its callee's contract: it meets `pre`, `footprint` and `post`
    unchanged, with arguments encoded by `forwarded`. The callee's arguments must be the
    forwarder's selected by `loads`, each kept as the forwarder reads it; each forwarder
    argument must reach the callee or be valid and not a span home under `pre`, since the
    forwarder checks them all; the call must expose no unspecified vector bits; and a narrowed
    return must not change the callee's result. -/
theorem MethodContract.Holds.forward {Input Output : Type}
    {contract : MethodContract Input Output}
    {program : CIL.Program} {method callee : Nat} {body calleeBody : CIL.Method}
    {loads : List Nat} {called : CIL.Extraction.MethodRef} {narrow : Option CIL.NarrowKind}
    {forwarded : Input → List Value} {post : Input → Memory → Memory → Output → Prop}
    (holds : contract.Holds program callee)
    (found : program[method]? = some body) (calleeFound : program[callee]? = some calleeBody)
    (forwards : Forwards body calleeBody loads called callee narrow)
    (selected : ∀ input,
      loads.map (fun index => (forwarded input)[index]?) = (contract.args input).map some)
    (narrowed : ∀ input initial, contract.pre input initial →
      ∀ pair ∈ loads.zip (contract.args input), LoadsUnchanged body pair.1 pair.2)
    (covered : ∀ input initial, contract.pre input initial → ∀ value ∈ forwarded input,
      value ∈ contract.args input ∨ (value.Valid initial ∧ value.isHome = false))
    (known : ∀ input initial, contract.pre input initial →
      (contract.args input).any Value.hasUnspecified = false)
    (unchanged : ∀ input initial final out, contract.post input initial final out →
      ReturnsUnchanged narrow (contract.results out))
    (prepared : ∀ input initial, contract.pre input initial →
      contract.pre input initial.enterActivation)
    (returned : ∀ input initial final out, contract.pre input initial →
      contract.post input initial.enterActivation final out → post input initial final out) :
    (contract.withArgs forwarded post).Holds program method := by
  intro input initial permitted
  obtain ⟨_, _, invoked, _, _⟩ := holds input initial permitted
  obtain ⟨_, _, _, _, _, calleeChecked, _, _⟩ := invoke_success_setup invoked
  have forwardedValid : ValuesValid initial (forwarded input) := by
    obtain ⟨same, valid⟩ := checkedValues_valid _ _ _ calleeChecked
    subst same
    exact fun value member =>
      (covered input initial permitted value member).elim (valid value) (·.1)
  have forwardedFree : ∀ value ∈ forwarded input, value.isHome = false := by
    have calleeFree := checkedValues_not_spanHome calleeChecked
    obtain ⟨same, _⟩ := checkedValues_valid _ _ _ calleeChecked
    rw [same] at calleeFree
    exact fun value member =>
      (covered input initial permitted value member).elim (calleeFree value) (·.2)
  have length : (contract.args input).length = loads.length := by
    simpa using (congrArg List.length (selected input)).symm
  have fetched : ∀ pc : Nat, body.code[pc]? = (forwarderCode loads called)[pc]? := by
    rw [forwards.code]; exact fun _ => rfl
  apply WP.adequate.mpr
  refine invoke_exists_of_run found (checkedValues_of_valid forwardedValid forwardedFree)
    (forwards.enterFrame _ _) ?_
  refine run_load_arguments found (fun value member => (forwardedValid value member).enterActivation)
    forwardedFree loads 0 [] (contract.args input)
    (fun position load located => ?_) (selected input) (narrowed input initial permitted) ?_
  · have bound : position < loads.length := (List.getElem?_eq_some_iff.mp located).1
    rw [Nat.zero_add, fetched, forwarderCode,
      List.getElem?_append_left (by simpa using bound), List.getElem?_map, located]
    rfl
  rw [Nat.zero_add, List.append_nil]
  -- The frame owns nothing, so leaving it keeps the callee's final memory.
  refine run_forward_call (called := called) (prefixes := {}) holds found calleeFound
    (by simp [fetched, forwarderCode]) rfl (by rw [forwards.arity, length])
    forwards.linked (by simp [fetched, forwarderCode]) forwards.returnsValue forwards.returnNarrow
    (unchanged input initial.enterActivation) (prepared input initial permitted)
    (known input initial permitted) (fun _ _ valid _ => valid) ?_
  rintro final values framed ⟨out, encoded, post⟩
  exact ⟨(Confined.enterActivation _ initial).trans framed, out, encoded,
    returned input initial final out permitted post⟩

#print axioms MethodContract.Holds.forward

/-- The body that loads the arguments at `loads` in order, loads the address of local 0,
    calls `method` with them and returns its result through `ret`. -/
def outForwarderCode (loads : List Nat) (method : CIL.Extraction.MethodRef) :
    List CIL.Instruction :=
  loads.map .ldarg ++ [.ldloca 0, .call method {}, .ret]

/-- `body` forwards the arguments it loads by `loads` to `method`, linked to `callee`, whose
    body is `calleeBody`, with the address of its only local, a byte home of `kind` created from
    `initial`, as a last out argument whose contents it drops; it declares the callee's
    return arity and has return storage `narrow`. References, spans, arrays and managed
    identities allocate no byte home, so
    `kind` excludes them. Any fitting initializer is accepted; the extractor emits
    `.unmodeled` without `InitLocals` and the kind's zero with it. -/
structure ForwardsOut (body calleeBody : CIL.Method) (loads : List Nat)
    (method : CIL.Extraction.MethodRef) (callee : Nat) (narrow : Option CIL.NarrowKind)
    (kind : CIL.LocalKind) (initial : CIL.Value) : Prop where
  code : body.code = outForwarderCode loads method
  arity : method.argumentCount = loads.length + 1
  linked : body.linkAt (loads.length + 1) = some (.direct callee)
  locals : body.locals = [initial]
  localKinds : body.localKinds = [kind]
  numeric : kind ≠ .reference
  notSpan : ∀ width writable, kind ≠ .span width writable
  notArray : ∀ element, kind ≠ .array element
  notPointer : ∀ signature, kind ≠ .methodPointer signature
  notTable : ∀ signature, kind ≠ .methodTable signature
  notObject : kind ≠ .object
  notStruct : ∀ size spans, kind ≠ .structWithSpans size spans
  fits : InitializerFits kind initial
  opaqueVectorLocals : body.opaqueVectorLocals = []
  parameterHomes : body.parameterHomes = []
  returnsValue : body.returnsValue = calleeBody.returnsValue
  returnNarrow : body.returnNarrow = narrow

/-- What a fresh numeric home created from `initial` holds: nothing known when `initial` is
    `.unmodeled`, and otherwise the bytes of `initial`'s number at the home's width. -/
def LocalHolds (kind : CIL.LocalKind) (initial : CIL.Value) (memory : Memory)
    (home : Reference) : Prop :=
  initial = .unmodeled ∨ ∃ number, localNumber kind initial = .ok number ∧
    read memory home (localWidth kind) 1 = .ok (numberBytes number (localWidth kind))

/-- A byte-backed local with a fitting initializer
    is one fresh writable byte home holding that initializer. -/
theorem make_fitting_local (memory : Memory) (activation : Nat) (kind : CIL.LocalKind)
    (initial : CIL.Value) (wellFormed : memory.WellFormed) (numeric : kind ≠ .reference)
    (notSpan : ∀ width writable, kind ≠ .span width writable)
    (notArray : ∀ element, kind ≠ .array element)
    (notPointer : ∀ signature, kind ≠ .methodPointer signature)
    (notTable : ∀ signature, kind ≠ .methodTable signature) (notObject : kind ≠ .object)
    (notStruct : ∀ size spans, kind ≠ .structWithSpans size spans)
    (fits : InitializerFits kind initial) :
    ∃ reference result,
      makeLocal activation kind initial memory =
        .ok (.bytes kind reference, [reference.allocation], result) ∧
      access result reference (localWidth kind) 1 true = .ok () ∧
      LocalHolds kind initial result reference := by
  by_cases unknown : initial = .unmodeled
  · subst unknown
    obtain ⟨reference, result, made, writable⟩ :=
      make_unknown_local memory activation kind wellFormed numeric notSpan notArray
        notPointer notTable notObject notStruct
    exact ⟨reference, result, made, writable, Or.inl rfl⟩
  · obtain ⟨number, encoded⟩ :=
      initializer_numeric_number fits numeric notSpan notArray notPointer notTable notObject
        notStruct unknown
    obtain ⟨reference, result, made, readback, writable, -⟩ :=
      make_numeric_local memory activation kind initial number wellFormed encoded
    exact ⟨reference, result, made, writable, Or.inr ⟨number, encoded, readback⟩⟩

#print axioms make_fitting_local

/-- Entering a `ForwardsOut` body creates its local as one fresh writable home holding its
    initializer, keeps the caller's memory below `nextIdentity` and stays well formed. -/
theorem ForwardsOut.enterFrame {body calleeBody : CIL.Method}
    {loads : List Nat} {method : CIL.Extraction.MethodRef} {callee : Nat}
    {narrow : Option CIL.NarrowKind} {kind : CIL.LocalKind} {initial : CIL.Value}
    (forwards : ForwardsOut body calleeBody loads method callee narrow kind initial)
    (args : List Value) (memory : Memory) (wellFormed : memory.WellFormed) :
    ∃ home result,
      CIL.Safety.enterFrame body args memory =
        .ok (⟨memory.nextIdentity, [.bytes kind home], [home.allocation], 0, []⟩, result) ∧
      memory.nextIdentity ≤ home.allocation ∧
      access result home (localWidth kind) 1 true = .ok () ∧
      LocalHolds kind initial result home ∧
      MemoryBelow memory.nextIdentity memory result ∧ result.WellFormed := by
  have start := memory.enterActivation_setup
  have formed := start.wellFormed wellFormed
  obtain ⟨home, result, made, writable, holds⟩ :=
    make_fitting_local memory.enterActivation memory.nextIdentity kind initial formed forwards.numeric
      forwards.notSpan forwards.notArray forwards.notPointer forwards.notTable forwards.notObject
      forwards.notStruct forwards.fits
  have fresh := (makeLocal_fresh _ _ _ _ _ _ _ made).2 home.allocation (by simp)
  refine ⟨home, result, ?_, Nat.le_trans start.fresh.1.next fresh.1, writable, holds,
    start.below.trans ((makeLocal_preserves_caller_memory _ _ _ _ _ _ _ made).weaken
      start.fresh.1.next), makeLocal_preserves_wellFormed _ _ _ _ _ _ _ formed made⟩
  simp only [CIL.Safety.enterFrame, forwards.opaqueVectorLocals, makeSelectedLocals,
    List.isEmpty_nil, ite_true, forwards.localKinds, forwards.locals, makeLocals, made,
    forwards.parameterHomes, makeParameterHomes,
    List.map_nil, Bind.bind, Except.bind, Pure.pure, Except.pure, List.append_nil]

#print axioms ForwardsOut.enterFrame

/-- A forwarder that passes a fresh local as a last out argument and drops it meets `outer`
    when its callee meets `inner` at `extend input home`, `home` being that local. Each
    argument must be valid and not a span home under `outer.pre` (`checked`), since the
    forwarder checks them all. The callee's arguments must be the forwarder's selected by
    `loads`, each kept as the forwarder reads it, and then `home`; its precondition must
    follow from `outer.pre` in the memory after frame entry, where `home` is fresh, writable
    over the local's width and holds its initializer; its footprint may name fresh storage or lie
    inside `outer.footprint`; its postcondition must give `outer.post` once the frame has
    expired; and its results must be scalars, which survive the expiry of `home`. The home's
    alignment is not surfaced. -/
theorem MethodContract.Holds.forward_out {Outer Inner Output : Type}
    {outer : MethodContract Outer Output} {inner : MethodContract Inner Output}
    {program : CIL.Program} {method callee : Nat} {body calleeBody : CIL.Method}
    {loads : List Nat} {called : CIL.Extraction.MethodRef} {narrow : Option CIL.NarrowKind}
    {kind : CIL.LocalKind} {initial : CIL.Value}
    (extend : Outer → Reference → Inner)
    (holds : inner.Holds program callee)
    (found : program[method]? = some body) (calleeFound : program[callee]? = some calleeBody)
    (forwards : ForwardsOut body calleeBody loads called callee narrow kind initial)
    (selected : ∀ input home,
      loads.map (fun index => (outer.args input)[index]?) ++
          [some (.reference (.address home))] =
        (inner.args (extend input home)).map some)
    (checked : ∀ input memory, outer.pre input memory →
      memory.WellFormed ∧ ValuesValid memory (outer.args input) ∧
        ∀ value ∈ outer.args input, value.isHome = false)
    (narrowed : ∀ input memory home, outer.pre input memory →
      ∀ pair ∈ loads.zip (inner.args (extend input home)), LoadsUnchanged body pair.1 pair.2)
    (known : ∀ input memory home, outer.pre input memory →
      (inner.args (extend input home)).any Value.hasUnspecified = false)
    (unchanged : ∀ input memory home entered final out, outer.pre input memory →
      inner.post (extend input home) entered final out →
      ReturnsUnchanged narrow (inner.results out))
    (results : ∀ out, outer.results out = inner.results out)
    (scalars : ∀ input memory home entered final out, outer.pre input memory →
      inner.post (extend input home) entered final out →
      ∀ value ∈ inner.results out, ∃ scalar, value = .scalar scalar)
    (prepared : ∀ input memory entered home, outer.pre input memory →
      MemoryBelow memory.nextIdentity memory entered → entered.WellFormed →
      memory.nextIdentity ≤ home.allocation →
      access entered home (localWidth kind) 1 true = .ok () →
      LocalHolds kind initial entered home →
      inner.pre (extend input home) entered)
    (footprint : ∀ input memory home, outer.pre input memory →
      memory.nextIdentity ≤ home.allocation →
      ∀ entry ∈ inner.footprint (extend input home),
        memory.nextIdentity ≤ entry.1.allocation ∨
          ∃ outerEntry ∈ outer.footprint input, Within entry outerEntry)
    (returned : ∀ input memory entered final left home out, outer.pre input memory →
      MemoryBelow memory.nextIdentity memory entered →
      MemoryBelow memory.nextIdentity final left → memory.nextIdentity ≤ home.allocation →
      Confined (inner.footprint (extend input home)) entered final →
      Confined (outer.footprint input) memory left →
      inner.post (extend input home) entered final out → outer.post input memory left out) :
    outer.Holds program method := by
  intro input memory permitted
  obtain ⟨formed, outerValid, outerFree⟩ := checked input memory permitted
  obtain ⟨home, entered, setup, fresh, writable, initialized, entryBelow, enteredFormed⟩ :=
    forwards.enterFrame (outer.args input) memory formed
  have owned := enterFrame_fresh _ _ _ _ _ setup
  have calleePre := prepared input memory entered home permitted entryBelow enteredFormed fresh
    writable initialized
  obtain ⟨loaded, rest, split, loadedSome, restSome⟩ :=
    List.map_eq_append_iff.mp (selected input home).symm
  have restHome : rest = [.reference (.address home)] := by
    cases rest with
    | nil => cases restSome
    | cons value more =>
      cases more with
      | nil => simpa using restSome
      | cons _ _ => cases restSome
  subst restHome
  have length : (inner.args (extend input home)).length = loads.length + 1 := by
    rw [split]; simpa using (congrArg List.length loadedSome)
  have fetched : ∀ pc : Nat,
      body.code[pc]? = (outForwarderCode loads called)[pc]? := by
    rw [forwards.code]; exact fun _ => rfl
  have loadedNarrowed : ∀ pair ∈ loads.zip loaded, LoadsUnchanged body pair.1 pair.2 := by
    intro pair member
    refine narrowed input memory home permitted pair ?_
    have same : loads.length = loaded.length := by
      have lengths := congrArg List.length loadedSome
      simp only [List.length_map] at lengths
      omega
    rw [split, ← List.append_nil loads, List.zip_append same]
    exact List.mem_append_left _ member
  have enteredValid := outerValid.preserve formed owned.1
  apply WP.adequate.mpr
  refine invoke_exists_of_run found (checkedValues_of_valid outerValid outerFree) setup ?_
  refine run_load_arguments found enteredValid outerFree loads 0 [] loaded
    (fun position load located => ?_) loadedSome.symm loadedNarrowed ?_
  · have bound : position < loads.length := (List.getElem?_eq_some_iff.mp located).1
    rw [Nat.zero_add, fetched, outForwarderCode,
      List.getElem?_append_left (by simpa using bound), List.getElem?_map, located]
    rfl
  rw [Nat.zero_add, List.append_nil]
  let frame : Frame := ⟨memory.nextIdentity, [.bytes kind home], [home.allocation], 0, []⟩
  have addressed : step body (.ldloca 0) loads.length (outer.args input) frame
      loaded.reverse entered =
        .ok (.next (loads.length + 1) (.reference (.address home) :: loaded.reverse) frame
          entered) := by
    have formedHome := access_reference_valid _ _ _ _ _ writable
    simp only [step, observerCount, unspecifiedOperands, List.take_zero, List.any_nil,
      Bool.false_eq_true, ↓reduceIte, frame, List.getElem?_cons_zero,
      localAddress, formValue, checkedAt, formedHome, Except.mapError, Bind.bind, Except.bind,
      Pure.pure, Except.pure]
  refine run_next_exists _ found (by simp [fetched, outForwarderCode]) addressed ?_
  have stack : .reference (.address home) :: loaded.reverse =
      (inner.args (extend input home)).reverse := by
    rw [split]; simp
  rw [stack]
  have exitFresh : ∀ id ∈ frame.owned, memory.nextIdentity ≤ id :=
    fun id member => (owned.2 id member).1
  refine run_forward_call (called := called) (prefixes := {}) holds found calleeFound
    (by simp [fetched, outForwarderCode]) rfl (by rw [forwards.arity, length]) forwards.linked
    (by
      rw [fetched, outForwarderCode, List.getElem?_append_right (by simp; omega)]
      simp [show loads.length + 1 + 1 - loads.length = 2 by omega])
    forwards.returnsValue forwards.returnNarrow
    (fun final out satisfied =>
      unchanged input memory home entered final out permitted satisfied)
    calleePre (known input memory home permitted) (fun final values valid returns => ?_)
    (fun final values framed returns => ?_)
  · obtain ⟨out, encoded, satisfied⟩ := returns
    intro value member
    obtain ⟨scalar, same⟩ :=
      scalars input memory home entered final out permitted satisfied value (encoded ▸ member)
    subst same
    exact valid _ member
  · have exitBelow := leaveFrame_preserves_memory_below frame final _ exitFresh
    have confined := Confined.across_frame entryBelow owned.1.next framed exitBelow
      (Nat.le_of_eq (leaveFrame_nextIdentity frame final).symm)
      (footprint input memory home permitted fresh)
    obtain ⟨out, encoded, satisfied⟩ := returns
    exact ⟨confined, out, encoded.trans (results out).symm,
      returned input memory entered final _ home out permitted entryBelow exitBelow fresh
        framed confined satisfied⟩

#print axioms MethodContract.Holds.forward_out

/-- The body that loads the arguments at `loads` in order, loads the address of local 0,
    calls `method` with them, loads local 0 and returns it through `ret`. -/
def outReturnForwarderCode (loads : List Nat) (method : CIL.Extraction.MethodRef) :
    List CIL.Instruction :=
  loads.map .ldarg ++ [.ldloca 0, .call method {}, .ldloc 0, .ret]

/-- `body` forwards the arguments it loads by `loads` to `method`, linked to the void `callee`,
    with the address of its only local (a byte home of `kind` created from `initial`) as a last
    out argument, then loads and returns that local with return storage `narrow`. -/
structure ForwardsOutReturn (body calleeBody : CIL.Method) (loads : List Nat)
    (method : CIL.Extraction.MethodRef) (callee : Nat) (narrow : Option CIL.NarrowKind)
    (kind : CIL.LocalKind) (initial : CIL.Value) : Prop where
  code : body.code = outReturnForwarderCode loads method
  arity : method.argumentCount = loads.length + 1
  linked : body.linkAt (loads.length + 1) = some (.direct callee)
  locals : body.locals = [initial]
  localKinds : body.localKinds = [kind]
  numeric : kind ≠ .reference
  notSpan : ∀ width writable, kind ≠ .span width writable
  notArray : ∀ element, kind ≠ .array element
  notPointer : ∀ signature, kind ≠ .methodPointer signature
  notTable : ∀ signature, kind ≠ .methodTable signature
  notObject : kind ≠ .object
  notStruct : ∀ size spans, kind ≠ .structWithSpans size spans
  fits : InitializerFits kind initial
  opaqueVectorLocals : body.opaqueVectorLocals = []
  parameterHomes : body.parameterHomes = []
  calleeVoid : calleeBody.returnsValue = false
  returnsValue : body.returnsValue = true
  returnNarrow : body.returnNarrow = narrow

/-- Entering a `ForwardsOutReturn` body creates its local as one fresh writable home holding its
    initializer, keeps the caller's memory below `nextIdentity` and stays well formed. -/
theorem ForwardsOutReturn.enterFrame {body calleeBody : CIL.Method}
    {loads : List Nat} {method : CIL.Extraction.MethodRef} {callee : Nat}
    {narrow : Option CIL.NarrowKind} {kind : CIL.LocalKind} {initial : CIL.Value}
    (forwards : ForwardsOutReturn body calleeBody loads method callee narrow kind initial)
    (args : List Value) (memory : Memory) (wellFormed : memory.WellFormed) :
    ∃ home result,
      CIL.Safety.enterFrame body args memory =
        .ok (⟨memory.nextIdentity, [.bytes kind home], [home.allocation], 0, []⟩, result) ∧
      memory.nextIdentity ≤ home.allocation ∧
      access result home (localWidth kind) 1 true = .ok () ∧
      LocalHolds kind initial result home ∧
      MemoryBelow memory.nextIdentity memory result ∧ result.WellFormed := by
  have start := memory.enterActivation_setup
  have formed := start.wellFormed wellFormed
  obtain ⟨home, result, made, writable, holds⟩ :=
    make_fitting_local memory.enterActivation memory.nextIdentity kind initial formed forwards.numeric
      forwards.notSpan forwards.notArray forwards.notPointer forwards.notTable forwards.notObject
      forwards.notStruct forwards.fits
  have fresh := (makeLocal_fresh _ _ _ _ _ _ _ made).2 home.allocation (by simp)
  refine ⟨home, result, ?_, Nat.le_trans start.fresh.1.next fresh.1, writable, holds,
    start.below.trans ((makeLocal_preserves_caller_memory _ _ _ _ _ _ _ made).weaken
      start.fresh.1.next), makeLocal_preserves_wellFormed _ _ _ _ _ _ _ formed made⟩
  simp only [CIL.Safety.enterFrame, forwards.opaqueVectorLocals, makeSelectedLocals,
    List.isEmpty_nil, ite_true, forwards.localKinds, forwards.locals, makeLocals, made,
    forwards.parameterHomes, makeParameterHomes,
    List.map_nil, Bind.bind, Except.bind, Pure.pure, Except.pure, List.append_nil]

#print axioms ForwardsOutReturn.enterFrame

/-- A forwarder that passes a fresh byte local as a last out argument to a void callee, loads
    that local and returns it meets `outer` when its callee meets `inner` at `extend input home`.
    The callee's postcondition must establish the bytes read back from `home` over `localWidth
    kind`, matching `outer.results` via `localScalar kind` (for an aggregate local, the raw
    `.aggregate bytes`). -/
theorem MethodContract.Holds.forward_out_return {Outer Inner Output : Type}
    {outer : MethodContract Outer Output} {inner : MethodContract Inner Output}
    {program : CIL.Program} {method callee : Nat} {body calleeBody : CIL.Method}
    {loads : List Nat} {called : CIL.Extraction.MethodRef} {narrow : Option CIL.NarrowKind}
    {kind : CIL.LocalKind} {initial : CIL.Value}
    (extend : Outer → Reference → Inner)
    (holds : inner.Holds program callee)
    (found : program[method]? = some body) (calleeFound : program[callee]? = some calleeBody)
    (forwards : ForwardsOutReturn body calleeBody loads called callee narrow kind initial)
    (selected : ∀ input home,
      loads.map (fun index => (outer.args input)[index]?) ++
          [some (.reference (.address home))] =
        (inner.args (extend input home)).map some)
    (checked : ∀ input memory, outer.pre input memory →
      memory.WellFormed ∧ ValuesValid memory (outer.args input) ∧
        ∀ value ∈ outer.args input, value.isHome = false)
    (narrowed : ∀ input memory home, outer.pre input memory →
      ∀ pair ∈ loads.zip (inner.args (extend input home)), LoadsUnchanged body pair.1 pair.2)
    (known : ∀ input memory home, outer.pre input memory →
      (inner.args (extend input home)).any Value.hasUnspecified = false)
    (unchanged : ∀ input memory home entered final out, outer.pre input memory →
      inner.post (extend input home) entered final out →
      ReturnsUnchanged narrow (outer.results out))
    (prepared : ∀ input memory entered home, outer.pre input memory →
      MemoryBelow memory.nextIdentity memory entered → entered.WellFormed →
      memory.nextIdentity ≤ home.allocation →
      access entered home (localWidth kind) 1 true = .ok () →
      LocalHolds kind initial entered home →
      inner.pre (extend input home) entered)
    (loaded : ∀ input memory entered final home out, outer.pre input memory →
      MemoryBelow memory.nextIdentity memory entered → memory.nextIdentity ≤ home.allocation →
      inner.post (extend input home) entered final out →
      ∃ bytes, read final home (localWidth kind) 1 = .ok bytes ∧
        outer.results out = [.scalar (localScalar kind bytes)])
    (footprint : ∀ input memory home, outer.pre input memory →
      memory.nextIdentity ≤ home.allocation →
      ∀ entry ∈ inner.footprint (extend input home),
        memory.nextIdentity ≤ entry.1.allocation ∨
          ∃ outerEntry ∈ outer.footprint input, Within entry outerEntry)
    (returned : ∀ input memory entered final left home out, outer.pre input memory →
      MemoryBelow memory.nextIdentity memory entered →
      MemoryBelow memory.nextIdentity final left → memory.nextIdentity ≤ home.allocation →
      Confined (inner.footprint (extend input home)) entered final →
      Confined (outer.footprint input) memory left →
      inner.post (extend input home) entered final out → outer.post input memory left out) :
    outer.Holds program method := by
  intro input memory permitted
  obtain ⟨formed, outerValid, outerFree⟩ := checked input memory permitted
  obtain ⟨home, entered, setup, fresh, writable, initialized, entryBelow, enteredFormed⟩ :=
    forwards.enterFrame (outer.args input) memory formed
  have owned := enterFrame_fresh _ _ _ _ _ setup
  have calleePre := prepared input memory entered home permitted entryBelow enteredFormed fresh
    writable initialized
  obtain ⟨loadedArgs, rest, split, loadedSome, restSome⟩ :=
    List.map_eq_append_iff.mp (selected input home).symm
  have restHome : rest = [.reference (.address home)] := by
    cases rest with
    | nil => cases restSome
    | cons value more =>
      cases more with
      | nil => simpa using restSome
      | cons _ _ => cases restSome
  subst restHome
  have length : (inner.args (extend input home)).length = loads.length + 1 := by
    rw [split]; simpa using (congrArg List.length loadedSome)
  have fetched : ∀ pc : Nat,
      body.code[pc]? = (outReturnForwarderCode loads called)[pc]? := by
    rw [forwards.code]; exact fun _ => rfl
  have loadedNarrowed : ∀ pair ∈ loads.zip loadedArgs, LoadsUnchanged body pair.1 pair.2 := by
    intro pair member
    refine narrowed input memory home permitted pair ?_
    have same : loads.length = loadedArgs.length := by
      have lengths := congrArg List.length loadedSome
      simp only [List.length_map] at lengths
      omega
    rw [split, ← List.append_nil loads, List.zip_append same]
    exact List.mem_append_left _ member
  have enteredValid := outerValid.preserve formed owned.1
  apply WP.adequate.mpr
  refine invoke_exists_of_run found (checkedValues_of_valid outerValid outerFree) setup ?_
  refine run_load_arguments found enteredValid outerFree loads 0 [] loadedArgs
    (fun position load located => ?_) loadedSome.symm loadedNarrowed ?_
  · have bound : position < loads.length := (List.getElem?_eq_some_iff.mp located).1
    rw [Nat.zero_add, fetched, outReturnForwarderCode,
      List.getElem?_append_left (by simpa using bound), List.getElem?_map, located]
    rfl
  rw [Nat.zero_add, List.append_nil]
  let frame : Frame := ⟨memory.nextIdentity, [.bytes kind home], [home.allocation], 0, []⟩
  have addressed : step body (.ldloca 0) loads.length (outer.args input) frame
      loadedArgs.reverse entered =
        .ok (.next (loads.length + 1) (.reference (.address home) :: loadedArgs.reverse) frame
          entered) := by
    have formedHome := access_reference_valid _ _ _ _ _ writable
    simp only [step, observerCount, unspecifiedOperands, List.take_zero, List.any_nil,
      Bool.false_eq_true, ↓reduceIte, frame, List.getElem?_cons_zero,
      localAddress, formValue, checkedAt, formedHome, Except.mapError, Bind.bind, Except.bind,
      Pure.pure, Except.pure]
  refine run_next_exists _ found (by simp [fetched, outReturnForwarderCode]) addressed ?_
  have stack : .reference (.address home) :: loadedArgs.reverse =
      (inner.args (extend input home)).reverse := by
    rw [split]; simp
  rw [stack]
  obtain ⟨_, _, invoked, _, _⟩ := holds (extend input home) entered calleePre
  obtain ⟨_, _, _, _, _, calleeChecked, _, _⟩ := invoke_success_setup invoked
  have calleeValid : ValuesValid entered (inner.args (extend input home)) := by
    obtain ⟨same, valid⟩ := checkedValues_valid _ _ _ calleeChecked
    exact same ▸ valid
  have calleeFree : ∀ value ∈ inner.args (extend input home), value.isHome = false := by
    have free := checkedValues_not_spanHome calleeChecked
    obtain ⟨same, _⟩ := checkedValues_valid _ _ _ calleeChecked
    rwa [same] at free
  have callFetched : body.code[loads.length + 1]? = some (.call called {}) := by
    simp [fetched, outReturnForwarderCode]
  refine run_call_of_contract holds (extend input home) found callFetched
    (step_call_loaded rfl (by rw [forwards.arity, length]) forwards.linked calleeValid calleeFree
      (known input memory home permitted)) rfl calleePre ?_
  intro final out call
  obtain ⟨_, invokedCall⟩ := call.invoked
  have emptyResults : inner.results out = [] := by
    obtain ⟨_, _, _, _, _, _, _, ran⟩ := invoke_success_setup invokedCall
    have arity := run_return_length _ _ _ _ _ _ _ _ _ _ _ calleeFound ran
    rw [forwards.calleeVoid] at arity
    exact List.eq_nil_of_length_eq_zero arity
  rw [emptyResults, List.nil_append]
  obtain ⟨bytes, readHome, resultEq⟩ :=
    loaded input memory entered final home out permitted entryBelow fresh call.post
  have loadFetched : body.code[loads.length + 1 + 1]? = some (.ldloc 0) := by
    rw [fetched, outReturnForwarderCode, List.getElem?_append_right (by simp; omega)]
    simp [show loads.length + 1 + 1 - loads.length = 2 by omega]
  have loadedStep : step body (.ldloc 0) (loads.length + 1 + 1) (outer.args input) frame [] final =
      .ok (.next (loads.length + 1 + 1 + 1) [.scalar (localScalar kind bytes)] frame final) := by
    have loadedLocal := loadLocal_of_read_numeric readHome forwards.numeric forwards.notSpan
      forwards.notArray forwards.notPointer forwards.notTable forwards.notObject
      forwards.notStruct
    simp only [step, observerCount, unspecifiedOperands, List.take_zero, List.any_nil,
      Bool.false_eq_true, ↓reduceIte, frame, List.getElem?_cons_zero, loadedLocal,
      Bind.bind, Except.bind, Pure.pure, Except.pure]
  refine run_next_exists _ found loadFetched loadedStep ?_
  have retFetched : body.code[loads.length + 1 + 1 + 1]? = some .ret := by
    rw [fetched, outReturnForwarderCode, List.getElem?_append_right (by simp; omega)]
    simp [show loads.length + 1 + 1 + 1 - loads.length = 3 by omega]
  have scalarKnown : [Value.scalar (localScalar kind bytes)].any Value.hasUnspecified = false := by
    simp [Value.hasUnspecified, localScalar_hasUnspecified forwards.numeric forwards.notSpan
      forwards.notArray forwards.notPointer forwards.notTable forwards.notObject]
  have scalarNumeric : numericValue (localScalar kind bytes) = true := by
    cases kind with
    | reference => exact (forwards.numeric rfl).elim
    | span width writableSpan => exact (forwards.notSpan width writableSpan rfl).elim
    | array element => exact (forwards.notArray element rfl).elim
    | methodPointer signature => exact (forwards.notPointer signature rfl).elim
    | methodTable signature => exact (forwards.notTable signature rfl).elim
    | object => exact (forwards.notObject rfl).elim
    | structWithSpans size spans => exact (forwards.notStruct size spans rfl).elim
    | _ => rfl
  have scalarChecked : ∀ m, [Value.scalar (localScalar kind bytes)].mapM (checkedValue m) =
      .ok [.scalar (localScalar kind bytes)] := by
    intro m
    simp [checkedValue, scalarNumeric, Bind.bind, Except.bind, Pure.pure, Except.pure]
  have retStep : step body .ret (loads.length + 1 + 1 + 1) (outer.args input) frame
      [.scalar (localScalar kind bytes)] final =
      .ok (.returned [.scalar (localScalar kind bytes)] final) :=
    step_return_unchanged forwards.returnNarrow
      (by simp [forwards.returnsValue]) scalarKnown (scalarChecked final)
      (resultEq ▸ unchanged input memory home entered final out permitted call.post)
  have exitFresh : ∀ id ∈ frame.owned, memory.nextIdentity ≤ id :=
    fun id member => (owned.2 id member).1
  refine run_return_exists found retFetched retStep (scalarChecked (leaveFrame frame final)) ?_
  have exitBelow := leaveFrame_preserves_memory_below frame final _ exitFresh
  have confined := Confined.across_frame entryBelow owned.1.next call.framed exitBelow
    (Nat.le_of_eq (leaveFrame_nextIdentity frame final).symm)
    (footprint input memory home permitted fresh)
  exact ⟨confined, out, resultEq.symm,
    returned input memory entered final _ home out permitted entryBelow exitBelow fresh
      call.framed confined call.post⟩

#print axioms MethodContract.Holds.forward_out_return

end CIL.Safety
