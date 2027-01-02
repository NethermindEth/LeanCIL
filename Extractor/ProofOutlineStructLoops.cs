using ILOpCode = System.Reflection.Metadata.ILOpCode;
using System.Text.RegularExpressions;
using Mono.Cecil;
using Mono.Cecil.Cil;

namespace Nethermind.LeanCIL;

internal static partial class ProofOutline
{
    [GeneratedRegex(@"\A(?:(?:added|loaded|stepped|memory|written|confined|held|formed|wellFormed|changed|" +
        @"confinedTotal|branch|normalized)\d+|(?:kept|owned)\d+Field\d+)\z")]
    private static partial Regex ReceiverFact { get; }

    /// <summary>A scalar field kept across iterations of a receiver loop.</summary>
    sealed record ReceiverField(string Name, string ReadName, string OwnedName, int Offset, bool Written)
    {
        internal string Address(string receiver) => Offset == 0 ? receiver : $"({receiver}.element 1 {Offset})";
    }

    /// <summary>A receiver loop with no frame-owned locals: its state records caller field contents and
    /// authority, and every generated path is checked against the extracted instructions.</summary>
    sealed class ReceiverLoop(Specification spec, Body body, Naming naming, Writer lean)
    {
        readonly bool plainReturn = LeanEmitter.Narrow(spec.Method.ReturnType) is null;
        string receiver => spec.Parameters[0].Name;
        readonly List<ReceiverField> fields = [];
        readonly Names identifiers = new(naming);
        ReceiverField? countdown;
        int header;
        int names;

        string Footprint => "[" + string.Join(", ", fields.Where(item => item.Written)
            .Select(item => $"({item.Address(receiver)}, 8)")) + "]";
        string Parameters => string.Join(" ", spec.Parameters.Select(parameter => parameter.Name));
        string StateType => $"State {receiver} initial";
        string HeaderTerm => $"(header {receiver} initial)";

        void Line(string text = "")
        {
            if (text.Length <= Writer.Limit) { lean.Line(text); return; }
            var terms = text.TrimStart().Terms().ToArray();
            lean.Wrapped(text[..(text.Length - text.TrimStart().Length)] + terms[0], terms.Skip(1), "");
        }

        internal string Generate()
        {
            foreach (var local in new[]
                { "state", "same", "checked", "next", "invariantHeld", "initialState", "formed" })
                identifiers.Claim(local, local);
            // User binders cannot capture the path facts or the state introduced below.
            var parameters = spec.Parameters.Select(parameter => parameter with
            {
                Name = identifiers.Claim(SafeName(parameter.Name), "argument")
            }).ToArray();
            spec = new(spec.Method, parameters, spec.Result, spec.Symbolic, spec.Classes);
            var loops = body.Loops();
            if (spec.Parameters.FirstOrDefault(parameter => parameter.Shape == ParameterShape.Narrow) is { } narrow)
                throw Unsupported(
                    $"A struct receiver loop reads word arguments only, and `{narrow.Name}` is a narrow integer");
            if (loops.Count != 1 || body.Method.BranchAt(loops[0].Latch) is not { Kind: not ILOpCode.Br } ||
                spec.Method.Body.Variables.Count != 0 || spec.Parameters.Any(parameter =>
                    parameter.Shape is not (ParameterShape.StructReference or ParameterShape.Scalar) ||
                    parameter.Shape == ParameterShape.Scalar && parameter.Width != 8) ||
                spec.Result is { Width: not 8 })
                throw Unsupported("A struct receiver loop needs one conditional back edge, no local homes, " +
                    "and word arguments with a void or 64-bit result");
            header = body.BlockStart(loops[0].Latch);
            for (var pc = 0; pc < body.Method.InstructionCount; pc++)
            {
                if (body.Method.StructFieldAt(pc) is not { Opcode: Code.Stfld or Code.Ldfld, IsAggregate: false,
                    Width: 8, Signed: false } access) continue;
                var offset = access.Offset;
                if (spec.Method.Body.Instructions[pc].Operand is not FieldReference reference)
                    throw Unsupported("A receiver field has no metadata name");
                var known = fields.FindIndex(field => field.Offset == offset);
                var written = access.Opcode == Code.Stfld;
                if (known >= 0) fields[known] = fields[known] with { Written = fields[known].Written || written };
                else
                {
                    if (fields.Any(field => field.Offset < offset + 8 && offset < field.Offset + 8))
                        throw Unsupported("A receiver loop touches overlapping fields");
                    var fieldName = char.ToLowerInvariant(reference.Name[0]) + reference.Name[1..];
                    var name = identifiers.Claim(SafeName(fieldName),
                        "valueAt" + offset);
                    fields.Add(new(name, identifiers.Claim(name + "Read", "readAt" + offset),
                        identifiers.Claim(name + "Owned", "ownedAt" + offset), offset, written));
                }
            }
            if (fields.Count == 0) throw Unsupported("A receiver loop has no scalar fields to bind");
            countdown = CountdownField(loops[0].Head, loops[0].Latch);
            Header(lean, spec, ["CIL.Verification", "CIL.Safety.LoopScaffold", "CIL.Safety.BufferContents",
                "CIL.Safety.LoopCallerFacts"], countdown is null
                ? "`invariant`, `measure` and `postcondition`" : "`invariant` and `postcondition`");
            var binders = spec.Parameters.Select(parameter => (parameter.Name, parameter.Lean)).ToArray();
            lean.Quiet();
            lean.Doc("Caller assumptions beyond the stated field access and initialization facts.");
            lean.Wrapped("def Precondition", Grouped(binders.Append(("initial", "Memory"))), ": Prop := sorry");
            lean.Quiet();
            lean.Doc("The required result and final caller-memory contents.");
            lean.Wrapped("def Postcondition", Grouped(binders.Concat([("initial", "Memory"), ("final", "Memory")])
                .Concat(spec.Result is null ? [] : [("result", "W64")])), ": Prop := sorry");
            Line();
            lean.Doc("Field values and the memory facts needed to execute another iteration.");
            Line($"structure State ({receiver} : Reference) (initial : Memory) where");
            Line("  memory : Memory");
            foreach (var field in fields) Line($"  {field.Name} : W64");
            Line("  wellFormed : memory.WellFormed");
            Line($"  formed : form memory {receiver} = .ok {receiver}");
            foreach (var field in fields)
            {
                Line($"  {field.ReadName} : Contents memory {field.Address(receiver)} 8 [{field.Name}]");
                if (field.Written)
                    Line($"  {field.OwnedName} : Writable memory {field.Address(receiver)} 8 0 1");
            }
            Line($"  confined : Confined {Footprint} initial memory");
            Line();
            lean.Doc("The checked cutpoint just before the loop condition loads its fields.");
            Line($"def header ({receiver} : Reference) (initial : Memory) (state : {StateType}) : LoopState :=");
            Line($"  ⟨{header}, ⟨initial.nextIdentity, [], [], 0, []⟩, [], state.memory⟩");
            lean.Quiet();
            lean.Doc("The property preserved at the loop condition.");
            lean.Wrapped("def invariant", Grouped(binders.Concat([("initial", "Memory"), ("state", StateType)])),
                ": Prop := sorry");
            lean.Quiet();
            lean.Doc("A natural number strictly decreasing on each continuing iteration.");
            lean.Wrapped("def measure", Grouped(binders.Concat([("initial", "Memory"), ("state", StateType)])),
                countdown is null ? ": Nat := sorry" : $": Nat := state.{countdown.Name}.toNat");
            lean.Wrapped("theorem correctness", Grouped(binders), ": Ensures Extracted.program 0");
            lean.Conjunction("    (fun args initial => ", [$"args = {spec.ArgumentValues}",
                $"∃ state : {StateType},\n        state.memory = initial ∧ Precondition {Parameters} initial"], ")");
            var result = spec.Result is null ? "results = []" : "∃ result : W64, results = [.scalar (.i64 result)]";
            lean.Conjunction("    (fun _ initial final results => ", [result,
                $"Confined {Footprint} initial final",
                $"Postcondition {Parameters} initial final{(spec.Result is null ? "" : " result")}"], ") := by");
            Line("  rintro args initial ⟨rfl, state, same, assumed⟩");
            Line($"  have checked : {spec.ArgumentValues}.mapM (checkedValue initial) =");
            Line($"      .ok {spec.ArgumentValues} := by simp [cil_checked, ← same, state.formed]");
            Line($"  have setup : enterFrame Extracted.method0 {spec.ArgumentValues} initial =");
            Line("      .ok (⟨initial.nextIdentity, [], [], 0, []⟩, initial.enterActivation) := by rfl");
            Line($"  refine invoke_loop_satisfies Extracted.program_method0 checked setup {HeaderTerm}");
            Line($"    (invariant {Parameters} initial) (measure {Parameters} initial) (fun start => ?_) ?_");
            Line("  ·");
            var entry = Path("state");
            entry.Memory = "initial.enterActivation";
            entry.Facts.Add("same");
            foreach (var field in fields)
            {
                Line($"    have {field.ReadName} := state.{field.ReadName}");
                Line($"    rw [same] at {field.ReadName}");
                entry.Reads[field.Offset] = field.ReadName + ".enterActivation";
                if (field.Written)
                {
                    Line($"    have {field.OwnedName} := state.{field.OwnedName}");
                    Line($"    rw [same] at {field.OwnedName}");
                    entry.Owned[field.Offset] = field.OwnedName;
                }
            }
            Line("    have formed : form initial " + receiver + " = .ok " + receiver + " := by");
            Line("      simpa only [same] using state.formed");
            Line("    have wellFormed : initial.WellFormed := by simpa only [same] using state.wellFormed");
            entry.Formed = "formed";
            entry.WellFormed = "(initial.enterActivation_setup.wellFormed wellFormed)";
            entry.Confined = "Confined.enterActivation _ initial";
            Walk(entry, 0, "    ", "start", false);
            Line("  · intro state invariantHeld next");
            Walk(Path("state"), header, "    ", "next", true);
            Footer(lean);
            return lean.ToString();
        }

        /// <summary>A field tested at the header and decremented once in a straight-line iteration.
        /// The generated proof checks the decrease against the actual next state.</summary>
        ReceiverField? CountdownField(int head, int latch)
        {
            var method = body.Method;
            if (head >= header || latch != header + 2 || method.BranchAt(latch) is not { Kind: ILOpCode.Brtrue } ||
                method.ArgumentAt(header) != 0 || method.StructFieldAt(header + 1) is not
                    { Opcode: Code.Ldfld, Width: 8, IsAggregate: false } test) return null;

            // Emit requires one back edge. Walk rejects every write except stfld on this receiver.
            var tested = spec.Method.Body.Instructions[header + 1].Operand;
            int? write = null;
            for (var pc = head; pc < header; pc++)
            {
                if (method.BranchAt(pc) is not null) return null;
                if (method.StructFieldAt(pc) is not { Opcode: Code.Stfld } store || store.Offset != test.Offset)
                    continue;
                if (write is not null || spec.Method.Body.Instructions[pc].Operand != tested) return null;
                write = pc;
            }
            if (write is not int destination) return null;
            // The subtraction consumes the tested field and either ldc.i8 1 or a widened ldc.i4.1.
            var subtract = destination - 1;
            var one = subtract - 1;
            if (one < head || method.StackCodeAt(subtract) != Code.Sub) return null;
            if (method.StackCodeAt(one) is Code.Conv_I8 or Code.Conv_U8) one--;
            var load = one - 1;
            if (load < head + 2 || method.ConstantAt(one) is not { Value: 1 } ||
                method.StructFieldAt(load) is not { Opcode: Code.Ldfld } source || source.Offset != test.Offset ||
                spec.Method.Body.Instructions[load].Operand != tested ||
                method.ArgumentAt(load - 1) != 0 || method.ArgumentAt(load - 2) != 0) return null;
            return fields.SingleOrDefault(field => field.Offset == test.Offset);
        }

        void Measure(string indent)
        {
            if (countdown is null)
            {
                lean.Noted(indent, "case measure => sorry", "The continuing iteration decreases");
                return;
            }
            var value = $"state.{countdown.Name}";
            Line($"{indent}case measure =>");
            Line($"{indent}  change ({value} - 1).toNat < {value}.toNat");
            Line($"{indent}  have nonzero : {value} ≠ 0#64 := by assumption");
            Line($"{indent}  have positive : 0 < {value}.toNat :=");
            Line($"{indent}    Nat.pos_of_ne_zero fun zero => nonzero (BitVec.eq_of_toNat_eq zero)");
            Line($"{indent}  rw [BitVec.toNat_sub_of_le]");
            Line($"{indent}  · exact Nat.sub_lt positive (by decide)");
            Line($"{indent}  · exact positive");
        }

        sealed class ReceiverPath
        {
            internal string Memory = "";
            internal string Formed = "";
            internal string WellFormed = "";
            internal string Confined = "";
            internal Dictionary<int, string> Values = [];
            internal Dictionary<int, string> Reads = [];
            internal Dictionary<int, string> Owned = [];
            internal List<string> Facts = [];
            /// <summary>The load and store-step facts a branch condition rewrites once a store has run.</summary>
            internal List<string> Rewritable = [];
            /// <summary>A field store has run on this path.</summary>
            internal bool Written;
            internal List<string> Stack = [];
            internal bool Stepped;
            internal ReceiverPath Copy() => new()
            {
                Memory = Memory, Formed = Formed, WellFormed = WellFormed, Confined = Confined,
                Values = new(Values), Reads = new(Reads), Owned = new(Owned), Facts = [.. Facts], Stack = [.. Stack],
                Stepped = Stepped, Rewritable = [.. Rewritable], Written = Written
            };
        }

        ReceiverPath Path(string state) => new()
        {
            Memory = state + ".memory", Formed = state + ".formed", WellFormed = state + ".wellFormed",
            Confined = state + ".confined", Values = fields.ToDictionary(field => field.Offset,
                field => state + "." + field.Name), Reads = fields.ToDictionary(field => field.Offset,
                field => state + "." + field.ReadName),
            Owned = fields.Where(field => field.Written).ToDictionary(field => field.Offset,
                field => state + "." + field.OwnedName), Facts = ["header", state + ".formed"]
        };

        string State(ReceiverPath path) => "⟨" + string.Join(", ", new[] { path.Memory }
            .Concat(fields.Select(field => path.Values[field.Offset]))
            .Concat([path.WellFormed, path.Formed]).Concat(fields.SelectMany(field => field.Written
                ? new[] { path.Reads[field.Offset], path.Owned[field.Offset] } : [path.Reads[field.Offset]]))
            .Append(path.Confined)) + "⟩";

        void Walk(ReceiverPath path, int pc, string indent, string hypothesis, bool iteration)
        {
            var visited = new HashSet<int>();
            while (pc < body.Method.InstructionCount)
            {
                if (pc == header && (path.Stepped || !iteration))
                {
                    if (path.Stack.Count != 0)
                        throw Unsupported("A receiver loop carries an operand stack at its head");
                    lean.Wrapped(indent + "refine loop_reaches_terminates ?_",
                        ($"({hypothesis} {State(path)} ?invariant" + (iteration ? " ?measure)" : ")")).Terms(), "");
                    lean.Wrapped(indent + "· cil_loop_steps", ("[" + string.Join(", ", path.Facts) + "]").Terms(), "");
                    lean.Noted(indent, "case invariant => sorry", "Establish the invariant at this loop head");
                    if (iteration) Measure(indent);
                    return;
                }
                if (!visited.Add(pc)) throw Unsupported("A receiver loop path cycles outside its cutpoint");
                path.Stepped = true;
                var op = body.Method.StackCodeAt(pc);
                string Pop()
                {
                    if (path.Stack.Count == 0) throw Unsupported("A receiver loop has a short symbolic stack");
                    var value = path.Stack[^1];
                    path.Stack.RemoveAt(path.Stack.Count - 1);
                    return value;
                }
                if (body.Method.ArgumentAt(pc) is int argument && MethodArguments.Plain(spec.Method, argument))
                    path.Stack.Add(spec.Parameters[argument].Name);
                else if (StructLiteral(body.Method.ConstantAt(pc)) is { } literal)
                {
                    if (literal.Width == 8) path.Stack.Add(literal.Term);
                    else if (pc + 1 < body.Method.InstructionCount &&
                        SizedConversion(body.Method.StackCodeAt(pc + 1)) is { Bytes: 8 } conversion)
                    {
                        var extension = conversion.Signed ? "signExtend" : "setWidth";
                        path.Stack.Add($"({literal.Term}.{extension} 64)");
                        pc++;
                    }
                    else throw Unsupported("A receiver loop needs 64-bit arithmetic and comparisons");
                }
                else if (op is Code.Conv_U8 or Code.Conv_I8 or Code.Conv_I or Code.Nop) { }
                else if (op is Code.Dup) path.Stack.Add(path.Stack[^1]);
                else if (ArithmeticSymbol(op) is { } symbol)
                {
                    var right = Pop();
                    var left = Pop();
                    path.Stack.Add($"({left} {symbol} {right})");
                }
                else if (body.Method.StructFieldAt(pc) is { Opcode: Code.Stfld or Code.Ldfld, IsAggregate: false,
                    Width: 8, Signed: false, Offset: var offset } fieldAccess)
                {
                    var field = fields.Single(field => field.Offset == offset);
                    var store = fieldAccess.Opcode == Code.Stfld;
                    var value = store ? Pop() : "";
                    if (Pop() != receiver) throw Unsupported("A receiver loop accesses another struct's field");
                    Access(path, field, store ? value : null, indent);
                    if (!store) path.Stack.Add(path.Values[field.Offset]);
                }
                else if (body.Method.BranchAt(pc) is { } jump)
                {
                    var target = jump.Target;
                    if (jump.Kind == ILOpCode.Br) { pc = target; continue; }
                    var right = Pop();
                    var operands = Body.BranchOperands(jump.Kind) == 1 ? new[] { right } : [Pop(), right];
                    var (condition, taken) = Body.Test(jump.Kind,
                        [.. operands.Select(term => new Body.Operand(term))], 64);
                    var fact = "branch" + ++names;
                    Line($"{indent}by_cases {fact} : {condition}");
                    var yes = path.Copy();
                    var no = path.Copy();
                    yes.Facts.Add(fact);
                    no.Facts.Add(fact);
                    Line(indent + "·");
                    NormalizeFacts(yes, fact, indent + "  ");
                    Walk(yes, taken ? target : pc + 1, indent + "  ", hypothesis, iteration);
                    Line(indent + "·");
                    NormalizeFacts(no, fact, indent + "  ");
                    Walk(no, taken ? pc + 1 : target, indent + "  ", hypothesis, iteration);
                    return;
                }
                else if (op is Code.Ret && plainReturn)
                {
                    lean.Wrapped(indent + "cil_loop_finish", ("[" + string.Join(", ", path.Facts
                        .Concat([path.Confined])) + "]").Terms(), "");
                    if (spec.Result is not null)
                        Line($"{indent}refine ⟨{Pop()}, rfl, {path.Confined}, ?_⟩");
                    else Line($"{indent}all_goals try (first | rfl | exact {path.Confined})");
                    lean.Noted(indent, "all_goals sorry", "Required postcondition at this return");
                    return;
                }
                else throw Unsupported(
                    $"A receiver loop does not yet outline {InstructionAt(spec.Method, pc)}");
                pc++;
            }
            throw Unsupported("A receiver loop path has no return or continuing head");
        }

        void NormalizeFacts(ReceiverPath path, string condition, string indent)
        {
            if (!path.Written) return;
            foreach (var fact in path.Rewritable.ToArray())
            {
                var normalized = "normalized" + ++names;
                Line($"{indent}have {normalized} := {fact}");
                Line($"{indent}try simp only [{condition}] at {normalized}");
                path.Facts.Add(normalized);
            }
        }

        /// <summary>A user name outside the numbered path-fact names emitted by the walk.</summary>
        static string SafeName(string name) => ReceiverFact.IsMatch(name) ? name + "Argument" : name;

        void Access(ReceiverPath path, ReceiverField field, string? value, string indent)
        {
            var index = ++names;
            var address = field.Address(receiver);
            Line($"{indent}have added{index} : add {path.Memory} {receiver} 1");
            Line($"{indent}    (BitVec.ofNat 64 {field.Offset}) = .ok {address} := by");
            Line($"{indent}  simpa using add_field (offset := {field.Offset}) {path.WellFormed} {path.Formed}");
            Line($"{indent}    (by simpa using read_access ({path.Reads[field.Offset]} 0 _ rfl))");
            path.Facts.Add("added" + index);
            if (value is null)
            {
                Line($"{indent}have loaded{index} := {path.Reads[field.Offset]}.load_word (index := 0) rfl");
                Line($"{indent}simp only [Reference.element_zero] at loaded{index}");
                path.Facts.Add("loaded" + index);
                path.Rewritable.Add("loaded" + index);
                return;
            }
            Line($"{indent}obtain ⟨memory{index}, written{index}, -, confined{index}, held{index}⟩ :=");
            Line($"{indent}  {path.Owned[field.Offset]}.write_one {value}");
            Line($"{indent}have stepped{index} : ∀ (body : CIL.Method) (operand : CIL.Extraction.FieldRef) signed,");
            Line($"{indent}    body.fieldShape operand = .value {field.Offset} 8 signed → ∀ pc args frame rest,");
            Line($"{indent}    step body (.stfld operand) pc args frame");
            Line($"{indent}      (.scalar (.i64 {value}) :: .reference (.address {receiver}) :: rest)");
            Line($"{indent}      {path.Memory} = .ok (.next (pc + 1) rest frame memory{index}) := by");
            Line($"{indent}  intro body operand signed shape pc args frame rest");
            Line($"{indent}  rw [step_stfld_value_i64_eq _ _ _ _ _ _ _ _ shape, added{index}]");
            Line($"{indent}  dsimp only [checkedAt, Except.mapError, bind, pure, Except.bind, Except.pure]");
            Line($"{indent}  rw [written{index}]");
            Line($"{indent}have formed{index} : form memory{index} {receiver} = .ok {receiver} :=");
            Line($"{indent}  (form_congr (by rw [write_allocations _ _ _ _ _ written{index}])).trans {path.Formed}");
            Line($"{indent}have wellFormed{index} := write_preserves_wellFormed _ _ _ _ _ " +
                $"{path.WellFormed} written{index}");
            foreach (var other in fields)
            {
                if (other != field)
                {
                    Line($"{indent}have kept{index}Field{other.Offset} := " +
                        $"{path.Reads[other.Offset]}.after_write_apart");
                    Line($"{indent}  written{index} " +
                        "(by simp [Apart, Reference.element, numberBytes_length] <;> omega)");
                    path.Reads[other.Offset] = $"kept{index}Field{other.Offset}";
                }
                if (other.Written)
                {
                    Line($"{indent}have owned{index}Field{other.Offset} := " +
                        $"{path.Owned[other.Offset]}.after_write written{index}");
                    path.Owned[other.Offset] = $"owned{index}Field{other.Offset}";
                }
            }
            Line($"{indent}have changed{index} : Confined {Footprint} {path.Memory} memory{index} :=");
            Line($"{indent}  confined{index}.widen (by simp)");
            Line($"{indent}have confinedTotal{index} := {path.Confined}.trans changed{index}");
            path.Memory = "memory" + index;
            path.Formed = "formed" + index;
            path.WellFormed = "wellFormed" + index;
            path.Confined = "confinedTotal" + index;
            path.Reads[field.Offset] = "held" + index;
            path.Values[field.Offset] = value;
            path.Facts.Add("written" + index);
            path.Facts.Add("stepped" + index);
            path.Written = true;
            path.Rewritable.Add("stepped" + index);
            path.Facts.Add(path.Formed);
        }
    }
}
