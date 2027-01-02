using ILOpCode = System.Reflection.Metadata.ILOpCode;
using System.Text.RegularExpressions;
using Mono.Cecil;
using Mono.Cecil.Cil;

namespace Nethermind.LeanCIL;

// A loop's state, cutpoint and per-path obligations, derived by evaluating the emitted
// operations symbolically. A path the evaluation cannot follow becomes a hole, never a guess.
internal static partial class ProofOutline
{
    /// <summary>A callee's exact signature, optionally continued across Lean string gaps.</summary>
    internal static string CalleeLiteral(string signature, int column)
    {
        const int Room = 96;
        var literal = IdentityText.Quote(signature);
        if (column + literal.Length <= Room) return literal;
        int cut = literal.LastIndexOf(',', Math.Clamp(Room - column - 2, 0, literal.Length - 1));
        if (cut < 0) cut = literal.IndexOf('(');
        // Lean consumes whitespace after the gap, so spaces in the signature precede it.
        while (literal[cut + 1] == ' ') cut++;
        const string Gap = "\\\n    ";
        // A member's name can leave no room for the start of its signature, which then takes a line of its own.
        var (lines, rest, quoted) = cut >= 0 && column + cut + 2 <= Writer.Limit
            ? (literal[..(cut + 1)] + Gap, literal[(cut + 1)..], true) : ("\n    ", literal, false);
        while (rest.Length > Writer.Limit - 4 &&
            Break(rest, Writer.Limit - 5, ',', quoted).Length is > 0 and var length)
            (lines, rest, quoted) = (lines + rest[..length] + Gap, rest[length..], true);
        if (rest.Length > Writer.Limit - 4) throw Unsupported($"the outline cannot wrap the signature {signature}");
        return lines + rest;
    }

    /// <summary>The source method and its loop and branch targets.</summary>
    sealed class Body(Method method)
    {
        internal Method Method { get; } = method;

        /// <summary>The number of stack values consumed by a normalized CIL branch.</summary>
        internal static int BranchOperands(ILOpCode kind) => kind switch
        {
            ILOpCode.Br => 0,
            ILOpCode.Brfalse or ILOpCode.Brtrue => 1,
            _ => 2
        };

        /// <summary>The proposition a conditional branch tests of its `bits`-bit operands' terms, and whether it
        /// is taken when the proposition holds; signed comparisons read the words through `toInt`. A literal
        /// operand is written as default `simp` writes it, so the split's fact rewrites a simplified goal.</summary>
        internal static (string Condition, bool TakenWhenTrue) Test(ILOpCode kind, Operand[] terms, int bits)
        {
            string Word(int index) => Literal(terms[index], bits);
            string Signed(int index) => terms[index].Numeral is { } numeral
                ? SignedValue(numeral, bits) : $"{terms[index].Term}.toInt";
            return kind switch
            {
                ILOpCode.Brfalse => ($"{terms[0].Term} = {Literal(new Operand("0", 0), bits)}", true),
                ILOpCode.Brtrue => ($"{terms[0].Term} = {Literal(new Operand("0", 0), bits)}", false),
                ILOpCode.Beq => ($"{Word(0)} = {Word(1)}", true),
                ILOpCode.Bne_un => ($"{Word(0)} = {Word(1)}", false),
                ILOpCode.Blt => ($"{Signed(0)} < {Signed(1)}", true),
                ILOpCode.Ble => ($"{Signed(0)} ≤ {Signed(1)}", true),
                ILOpCode.Bgt => ($"{Signed(1)} < {Signed(0)}", true),
                ILOpCode.Bge => ($"{Signed(1)} ≤ {Signed(0)}", true),
                ILOpCode.Blt_un => ($"{Word(0)} < {Word(1)}", true),
                ILOpCode.Ble_un => ($"{Word(0)} ≤ {Word(1)}", true),
                ILOpCode.Bgt_un => ($"{Word(1)} < {Word(0)}", true),
                ILOpCode.Bge_un => ($"{Word(1)} ≤ {Word(0)}", true),
                _ => throw new ArgumentException(
                    $"`{kind.ToString().ToLowerInvariant()}` is not a conditional branch", nameof(kind))
            };
        }

        /// <summary>A decimal literal as the `bits`-bit word `simp` normalizes it to, such as `0#32`; any
        /// other term is returned as it is.</summary>
        internal static string Literal(Operand operand, int bits) =>
            operand.Numeral is null ? operand.Term : $"{operand.Term}#{bits}";

        /// <summary>A term of a branch test, with its value when the term is a bare numeral.</summary>
        internal readonly record struct Operand(string Term, long? Numeral = null);

        /// <summary>The integer a `bits`-bit decimal literal reads as through `toInt`, as `simp` writes it.</summary>
        static string SignedValue(long numeral, int bits)
        {
            var value = new System.Numerics.BigInteger(numeral) %
                (System.Numerics.BigInteger.One << bits);
            if (value >= System.Numerics.BigInteger.One << (bits - 1)) value -= System.Numerics.BigInteger.One << bits;
            var text = LeanText.Integer(value);
            return value.Sign < 0 ? $"({text})" : text;
        }

        /// <summary>Each loop as its head and latch, the last pc branching back to it, in head order.</summary>
        internal List<(int Head, int Latch)> Loops() => Enumerable.Range(0, Method.InstructionCount)
            .Select(pc => (Target: Method.BranchAt(pc)?.Target, Pc: pc))
            .Where(edge => edge.Target is { } target && target <= edge.Pc)
            .GroupBy(edge => edge.Target!.Value).OrderBy(group => group.Key)
            .Select(group => (group.Key, group.Max(edge => edge.Pc))).ToList();

        /// <summary>The first pc of the basic block holding `pc`.</summary>
        internal int BlockStart(int pc)
        {
            var leaders = new SortedSet<int> { 0 };
            for (var index = 0; index < Method.InstructionCount; index++)
            {
                var branch = Method.BranchAt(index);
                if (branch is { } jump) leaders.Add(jump.Target);
                if (branch is not null || Method.StackCodeAt(index) is Code.Ret)
                    leaders.Add(index + 1);
            }
            return leaders.Where(leader => leader <= pc).Max();
        }

    }

    enum Part { Word, Field, Span, Object }

    /// <summary>One value of the loop state: a numeric local, a struct field, a span's suffix or an object
    /// reference local.</summary>
    sealed record Component(string Name, Part Part, int Width, int Slot, int Offset, Parameter? Span);

    /// <summary>A frame slot: a local's home, or a span parameter's home. A parameter's span slot holds the
    /// argument on entry, so the entry frame names it; a span local's holds nothing until it is assigned.
    /// </summary>
    sealed record Slot(int Index, LocalKind Kind, string? Home, int Layout, Component[] Components,
        bool Argument = false);

    abstract record Value;
    /// <summary>A word the outline names by `Term`; `Stacked` is its stack entry when the step leaves it in a
    /// form other than `Term`, which a test reads simplified.</summary>
    sealed record Number(string Term, int Width, long? Value = null, bool Narrow = false, string? Stacked = null)
        : Value
    {
        /// <summary>The word is a bare numeral, whose value is `Value`.</summary>
        internal bool Literal => Value is not null;
    }
    sealed record Unknown(string What) : Value;
    sealed record LocalValue(int Slot) : Value;
    sealed record LocalAddressValue(int Slot) : Value;
    sealed record Element(int Component) : Value;
    sealed record SpanLengthValue(int Component) : Value;
    sealed record Sliced(int Component) : Value;
    sealed record ReferenceArgument(string Name) : Value;
    sealed record ObjectTerm(string Term) : Value;
    /// <summary>An array argument, destructured into its base and length before the loop.</summary>
    sealed record WordArrayArgument(Parameter Array) : Value;
    /// <summary>The 64-bit length `ldlen` pushes for an array argument.</summary>
    sealed record ArrayLengthValue(Parameter Array) : Value;
    /// <summary>A span argument, which a span local copies before the loop.</summary>
    sealed record SpanArgument(Parameter Span) : Value;
    /// <summary>The span over a whole array argument that a span local holds before the loop.</summary>
    sealed record SpannedArray(Parameter Array) : Value;
    /// <summary>`Unsafe.Add` of a reference argument and a word index, scaled by `Width` bytes.</summary>
    sealed record AddedReference(string Base, string Index, int Width) : Value;

    /// <summary>A span's suffix at a point of a path: its view, remaining elements and checked fact. A
    /// Written span's remaining part is its length, and its fact a `WritableSpan`.</summary>
    sealed record SpanTerm(string View, string Remaining, string Checked, bool Caseable, string? Head = null,
        string? Tail = null, bool Written = false);

    /// <summary>One point of a symbolic path: where it is, its stack and loop state, and the case-split
    /// facts the tactics need, with the pc at which the proof goal currently stands.</summary>
    sealed class PathState
    {
        internal int Pc;
        internal int GoalPc;
        internal List<Value> Stack = [];
        internal object[] State = [];
        internal List<string> Facts = [];
        internal bool Called;
        // A store replaces the head's memory, at which liveness and write authority are asked.
        internal bool Moved;
        internal HashSet<string> Obtained = [];

        internal PathState Copy() => new()
        {
            Pc = Pc, GoalPc = GoalPc, Stack = [.. Stack], State = [.. State], Facts = [.. Facts],
            Called = Called, Moved = Moved, Obtained = [.. Obtained]
        };
    }

    /// <summary>What an evaluated operation does to the walk.</summary>
    enum Event { Continue, Branch, Call, Return, Stop }

    [GeneratedRegex(@"(?<![.\w])[A-Za-z_]\w*\b")]
    private static partial Regex HeaderName { get; }

    [GeneratedRegex(@"\A[A-Za-z_][\w.]*\z")]
    private static partial Regex IndexName { get; }

    sealed class LoopOutline(Extraction extraction, Specification spec, Body body,
        IReadOnlyList<(int Head, int Latch)> loops, Names names)
    {
        // The loop a walk is in; a path leaving it for the next loop's head chains into that loop.
        int active;
        (int Head, int Latch) loop => loops[active];

        /// <summary>The suffix of the names bound for loop `index`: none for the first, its ordinal after.</summary>
        static string Suffix(int index) =>
            index == 0 ? "" : (index + 1).ToString(System.Globalization.CultureInfo.InvariantCulture);

        readonly MethodDefinition method = extraction.Methods[0];
        readonly Dictionary<int, int> homes = extraction.Emitted[0].Frame.IndexParameterHomes();
        readonly FieldViews views = new(extraction);
        readonly List<Slot> slots = [];
        readonly List<Component> components = [];
        readonly Dictionary<int, string> callees = [];
        int branches;
        string stopReason = "";

        internal string Emit(Writer lean)
        {
            Frame();
            Callees();
            var entry = EntryState();
            var entryProblem = AdvanceEntry(entry);
            if (entryProblem is null) sum = DiscoverSum(entry);
            var imports = new List<string> { "CIL.Verification", "CIL.StructuralLabels" };
            if (callees.Count > 0) imports.Add("CIL.MethodIdentity");
            imports.Add("CIL.Safety.LoopScaffold");
            if (spec.Parameters.Any(parameter => parameter.Shape == ParameterShape.Reference) &&
                Enumerable.Range(0, body.Method.InstructionCount).Any(pc =>
                    body.Method.StackCodeAt(pc) is Code.Add || body.Method.StackCodeAt(pc) is null &&
                    UnsafeModels.Offset(method.Body.Instructions[pc], extraction.Architecture) is not null) ||
                callees.Keys.Any(index => Branches(extraction, index)) || Indexed.Any())
                imports.Add("CIL.Safety.LoopObligations");
            if (spec.Framed) imports.Add("CIL.Safety.ObjectFields");
            if (spec.Parameters.Any(parameter => parameter.Writable)) imports.Add("CIL.Safety.SpanWrites");
            else if (SpanParameters.Any()) imports.Add("CIL.Safety.SpanContents");
            if (WordArrays.Any()) imports.Add("CIL.Safety.ArrayContents");
            Header(lean, spec, imports, sum is null
                ? "`invariant`, `measure`, `postcondition` and `precondition` (at a call)" : "`postcondition`");
            foreach (var index in callees.Keys.Order()) Contract(lean, index);
            spec.NonNull = [.. Indexed];
            spec.Placeholders(lean);
            Entry(lean);
            StateAndHeader(lean);
            spec.Statement(lean);
            Proof(lean, entry, entryProblem);
            Footer(lean);
            return lean.ToString();
        }

        string Memory => spec.Symbolic ? "memory" : "Memory.empty";
        string[] Homes => slots.Where(slot => slot.Home is not null).Select(slot => slot.Home!).ToArray();
        IEnumerable<Parameter> SpanParameters => spec.Parameters.Where(p => p.Shape == ParameterShape.Span);
        IEnumerable<Parameter> WordArrays => spec.Parameters.Where(p => p.Shape == ParameterShape.WordArray);

        // WordArrays a span local spans whole; the loop reaches them through the span, never by index.
        readonly List<Parameter> spanned = [];

        /// <summary>The array arguments the loop indexes, destructured into a base and a length.</summary>
        IEnumerable<Parameter> Indexed => WordArrays.Except(spanned);

        /// <summary>An array argument as the proof writes it once destructured: addressed, at its length.</summary>
        static string Destructured(Parameter array) =>
            $"⟨.address {array.Name}Base, {array.Name}Length, {array.ArrayElement}⟩";

        /// <summary>The theorem's arguments as the proof names them after the arrays are destructured.</summary>
        string Arguments => string.Join(" ", spec.Binders.Select(binder =>
            Indexed.FirstOrDefault(array => array.Name == binder.Name) is { } array
                ? Destructured(array) : binder.Name));

        /// <summary>Close a side condition of an array access from the author's definitions, with the steps that
        /// reduce a destructured array's storage span and footprint.</summary>
        void ArrayObligation(Writer lean, string indent)
        {
            lean.Line($"{indent}  cil_loop_obligation [invariant, Precondition, {(Writes ? "footprint, " : "")}" +
                "ArrayView.storage,");
            var footprint = Indexed.Any(array => array.Writable) ? "SpanView.footprint, " : "";
            lean.Line($"{indent}    {footprint}ManagedReference.address.injEq, forall_eq', CIL.ArrayElement.width]");
        }

        string Location(int pc) => ProofOutline.Location(method, pc);

        void Frame()
        {
            var frame = extraction.Emitted[0].Frame;
            var kinds = frame.LocalKinds;
            var localNames = method.Body.Variables.Select(variable =>
                method.DebugInformation.TryGetName(variable, out var name) ? name : null).ToArray();
            for (var index = 0; index < kinds.Count; index++)
            {
                var kind = kinds[index];
                var name = names.Claim(localNames[index], "local" + index);
                var home = $"home{index}";
                if (kind is LocalKind.Word32 or LocalKind.Word64)
                {
                    var width = kind is LocalKind.Word64 ? 8 : 4;
                    Add(new(index, kind, home, -1, [new(name, Part.Word, width, index, 0, null)]));
                }
                else if (kind is LocalKind.Aggregate)
                    Add(Aggregate(index, kind, home, name));
                else if (kind is LocalKind.Object)
                    Add(new(index, kind, null, -1, [new(name, Part.Object, 8, index, 0, null)]));
                else if (kind is LocalKind.Span)
                {
                    var source = SpanSource(index, kind, name);
                    Add(new(index, kind, null, -1, [new(name, Part.Span, source.Width, index, 0, source)]));
                }
                else throw Unsupported($"local `{name}` has kind {kind.ToLean()}");
            }
            foreach (var (argument, kind) in frame.ParameterHomes)
            {
                var parameter = spec.Parameters[argument];
                if (parameter.Shape != ParameterShape.Span || kind != SpanKind(parameter))
                    throw Unsupported($"parameter `{parameter.Name}` is assigned or addressed in the body; new-proof " +
                        "follows reassigned span parameters only");
                if (components.Any(component => component.Span == parameter))
                    throw Unsupported($"span parameter `{parameter.Name}` is both reassigned and copied to a local");
                Add(new(slots.Count, kind, null, -1,
                    [new(parameter.Name, Part.Span, parameter.Width, slots.Count, 0, parameter)], Argument: true));
            }
            if (components.Count == 0) throw Unsupported("its loop keeps no state in locals");
        }

        static LocalKind SpanKind(Parameter span) => new LocalKind.Span(span.Width, span.Writable);

        /// <summary>The argument a span local is assigned once, before its loop, from: a span argument it copies or
        /// an array argument it spans whole. Its other stores are the loop's `Slice(1)` of itself.</summary>
        Parameter SpanSource(int local, LocalKind kind, string name)
        {
            var outline = body.Method;
            var refused = Unsupported($"span local `{name}` is not assigned once from a span argument or from the " +
                "whole of an array argument");
            int store = -1;
            for (int pc = 1; pc < outline.InstructionCount; pc++)
            {
                if (outline.StackCodeAt(pc) is not null ||
                    InstructionOperands.StoreSlot(method, method.Body.Instructions[pc], homes) != local) continue;
                if (outline.StackCodeAt(pc - 1) is null &&
                    Spans.MemberWidth(method.Body.Instructions[pc - 1], "Slice", 1, extraction.Architecture) != null)
                    continue;
                if (store >= 0 || pc >= loops[0].Head) throw refused;
                store = pc;
            }
            if (store < 0) throw refused;
            Parameter Argument(int pc) => body.Method.ArgumentAt(pc) is int argument && MethodArguments.Plain(spec.Method, argument)
                ? spec.Parameters[argument] : throw refused;
            Parameter source;
            if (body.Method.ArgumentAt(store - 1).HasValue)
                source = Argument(store - 1);
            else if (store >= 2 && Argument(store - 2) is { Shape: ParameterShape.WordArray } array &&
                outline.StackCodeAt(store - 1) is null &&
                Spans.ArrayView(method.Body.Instructions[store - 1], extraction.Architecture, wholeOnly: true) is { } whole &&
                whole.Writable == array.Writable && whole.Element == array.Element)
                source = array;
            else throw refused;
            if (source.Shape is not (ParameterShape.Span or ParameterShape.WordArray) || kind != SpanKind(source))
                throw refused;
            if (components.Any(component => component.Span == source))
                throw Unsupported($"span local `{name}` copies an argument another span local holds");
            if (source.Shape == ParameterShape.WordArray)
            {
                // An array read other than through the span is indexed, which a spanned array is not destructured for.
                var argument = Array.IndexOf(spec.Parameters, source);
                for (var pc = 0; pc < outline.InstructionCount; pc++)
                    if (pc != store - 2 && body.Method.ArgumentAt(pc) == argument)
                        throw Unsupported($"array `{source.Name}` is both spanned by `{name}` and read directly");
                spanned.Add(source);
            }
            return source;
        }

        void Add(Slot slot)
        {
            slots.Add(slot);
            components.AddRange(slot.Components);
        }

        Slot Aggregate(int index, LocalKind kind, string home, string name)
        {
            var type = method.Body.Variables[index].VariableType;
            var identity = LayoutEvidence.Identity(type);
            var layout = LayoutIndex(extraction, identity);
            if (layout < 0) throw Unsupported($"no layout for local `{name}`");
            var fields = extraction.Layouts[layout].Fields;
            var named = type.Resolve()?.Fields.Where(field => !field.IsStatic).ToArray() ?? [];
            if (fields.Any(field => field.IsAggregate) || named.Length != fields.Count)
                throw Unsupported($"struct local `{name}` nests a struct");
            return new(index, kind, home, layout, fields.Select((field, position) =>
            {
                var fieldName = named[position].Name;
                var component = names.Claim(name + char.ToUpperInvariant(fieldName[0]) + fieldName[1..],
                    $"{name}Field{position}");
                return new Component(component, Part.Field, field.Width, index, field.Offset, null);
            }).ToArray());
        }

        // Callees are named for their methods so a reader can match each contract to its call.
        void Callees()
        {
            for (var pc = 0; pc < body.Method.InstructionCount; pc++)
                if (body.Method.CallAt(pc) is { Kind: not CallKind.Tail } call)
                {
                    var index = call.Method;
                    if (callees.ContainsKey(index)) continue;
                    var callee = extraction.Methods[index];
                    callees[index] = names.Claim(char.ToLowerInvariant(callee.Name[0]) + callee.Name[1..],
                        "callee" + index);
                }
        }

        // A product type, parenthesized only when it has several factors.
        static string Product(IEnumerable<string> factors)
        {
            var all = factors.ToArray();
            return all.Length == 1 && !all[0].Contains(' ') ? all[0] : "(" + string.Join(" × ", all) + ")";
        }

        static string Projection(string root, int index, int count) =>
            count == 1 ? root : root + string.Concat(Enumerable.Repeat(".2", index)) + (index == count - 1 ? "" : ".1");

        string ValuesType => Product(components.Select(component => component.Part switch
        {
            Part.Span => component.Span!.Writable ? $"WritableSuffix {Memory} written {component.Width}"
                : $"SpanSuffix {Memory} {component.Width} false",
            Part.Object => "ManagedReference",
            _ => WordType(component.Width)
        }));

        void Contract(Writer lean, int index)
        {
            var callee = extraction.Methods[index];
            var name = callees[index];
            var receiver = callee.DeclaringType.Name;
            var declared = (callee.HasThis
                ? new[]
                {
                    (Name: char.ToLowerInvariant(receiver[0]) + receiver[1..], Type: (TypeReference)callee.DeclaringType)
                }
                : []).Concat(callee.Parameters.Select(parameter => (parameter.Name, Type: parameter.ParameterType)))
                .ToArray();
            var inputs = declared.Select(parameter => parameter.Type switch
            {
                ByReferenceType reference when ElementWidth(reference.ElementType) is { } width =>
                    (Type: "Reference", Width: width, Reference: true, Object: (TypeReference?)null, Span: false),
                var type when WrittenSpanWidth(type) is { } width =>
                    (Type: "SpanView", Width: width, Reference: false, Object: null, Span: true),
                var type when ElementWidth(type) is { } width =>
                    (Type: WordType(width), Width: width, Reference: false, Object: null, Span: false),
                var type when ObjectTypes.Is(type) =>
                    (Type: "Reference", Width: 8, Reference: false, Object: type, Span: false),
                var type => throw Unsupported($"callee {callee.Name} takes {type.FullName}")
            }).ToArray();
            var output = callee.ReturnType.FullName == "System.Void" ? (int?)null : ElementWidth(callee.ReturnType)
                ?? throw Unsupported($"callee {callee.Name} returns {callee.ReturnType.FullName}");
            var binding = $"bind_callee {name} {name}Body := ";
            lean.Line($"""{binding}{CalleeLiteral(callee.FullName, binding.Length)}""");
            lean.Line("  from Extracted.method0");
            lean.Line();
            // An object callee whose body the outline reads gets the contract that body meets, proved.
            if (inputs.Any(input => input.Object is not null) && Summarize(extraction, index, name, views) is { } read)
            {
                CalleeContract(lean, read, name);
                return;
            }
            var variables = Variables(declared.Select(parameter => parameter.Name));
            var single = inputs.Length == 1 ? variables[0] : "input";
            string Input(int position) => inputs.Length == 1 ? single : Projection("input", position, inputs.Length);
            var inputType = inputs.Length == 0 ? "Unit" : Product(inputs.Select(input => input.Type));
            var outputType = output is { } width ? WordType(width) : "Unit";
            var store = Stores(index);
            var spanStore = SpanStores(extraction, index);
            if (store is not null)
            {
                lean.Doc($"`{callee.Name}` stores its argument through its reference, given write authority over",
                    "the element, and touches nothing else: the contract its body meets.");
            }
            else if (spanStore is not null)
            {
                lean.Doc($"`{callee.Name}` stores its argument into the first element of a nonempty",
                    "writable span, and touches nothing outside the span's bytes: the contract its body",
                    "meets.");
            }
            else
            {
                lean.Doc($"`{callee.Name}` at its calls from the loop: replace `pre` and `post`, and widen",
                    "`footprint` if it changes more of the caller's memory.");
            }
            lean.Wrapped($"def {name}Contract : MethodContract", [.. Spaced(inputType), outputType], "where");
            var arguments = string.Join(", ", inputs.Select((input, position) =>
                input.Reference ? $".reference (.address {Input(position)})"
                : input.Span ? $".bufferSpan {Input(position)}"
                : input.Object is not null ? $".object (.address {Input(position)})"
                : $".scalar ({ScalarConstructor(input.Width)} {Input(position)})"));
            lean.Line($"  args {(inputs.Length == 0 ? "_" : single)} := [{arguments}]");
            lean.Line(output is { } returned ? $"  results result := [.scalar ({ScalarConstructor(returned)} result)]"
                : "  results _ := []");
            lean.Line(store is { } stored
                ? $"  pre {single} memory := Writable memory {Input(stored.Slot)} {stored.Width} 0 1"
                : spanStore is { } lent
                    ? $"  pre {single} memory := ∃ rest, WritableSpan memory {Input(0)}.footprint {Input(0)} " +
                        $"{lent.Width} (rest + 1)"
                : "  pre _ _ := sorry");
            var entries = string.Join(", ", inputs.SelectMany((input, position) =>
                input.Reference ? [$"({Input(position)}, {input.Width})"]
                : input.Object is { } type ? views.Of(type).Where(field => field.Stored)
                    .Select(field => $"{field.Lean}.entry {Input(position)}")
                : Enumerable.Empty<string>()));
            // A span argument may be written anywhere in its bytes.
            var footprint = (entries.Length == 0 ? [] : new[] { $"[{entries}]" }).Concat(inputs
                .Select((input, position) => input.Span ? $"{Input(position)}.footprint" : null).OfType<string>())
                .ToArray();
            lean.Line(footprint.Length == 0 ? "  footprint _ := []"
                : $"  footprint {single} := {string.Join(" ++ ", footprint)}");
            if (spanStore is { } filled)
            {
                lean.Line($"  post {single} _ final _ := ∀ base, {Input(0)}.reference = .address base →");
                lean.Line($"    Contents final base {filled.Width} [{Input(1)}]");
            }
            else
                lean.Line(store is { } written
                    ? $"  post {single} _ final _ := Contents final {Input(written.Slot)} {written.Width} " +
                        $"[{Input(written.Value)}]"
                    : "  post _ _ _ _ := sorry");
            lean.Line();
            var steppable = output is not null &&
                inputs.All(input => !input.Reference && !input.Span && input.Object is null) &&
                Computes(extraction, index);
            var pattern = inputs.Length switch
            {
                0 => "-",
                1 => single,
                _ => "⟨" + string.Join(", ", variables) + "⟩"
            };
            lean.Doc($"`{callee.Name}` meets its contract; the loop proof uses only the contract.");
            lean.Line($"theorem {name}_holds : {name}Contract.Holds Extracted.program {name} := by");
            if (steppable || Branches(extraction, index))
                WordCalleeProof(lean, extraction, index, name, pattern, variables, kept: false);
            else if (store is { } body)
            {
                var value = variables[body.Value];
                lean.Line($"  rintro {pattern} memory writable");
                lean.Line($"  dsimp only [{name}Contract] at writable");
                lean.Line($"  obtain ⟨after, wrote, formed, confined, filled⟩ := writable.enterActivation.write_one {value}");
                lean.Line(
                    "  refine MethodContract.Holds.intro after () ?_ ((Confined.enterActivation _ _).trans confined)");
                lean.Line("    filled");
                lean.Line($"  cil_checked_steps [{body.Lemma} wrote, formed]");
            }
            else if (spanStore is { } spanBody)
                SpanStoreContract(lean, index, name, pattern, variables[1], spanBody.Lemma);
            else
            {
                var reason = inputs.Any(input => input.Reference) ? "it writes through a reference"
                    : inputs.Any(input => input.Span) ? "it writes through a span"
                    : inputs.Any(input => input.Object is not null) ? "it takes an object, whose fields need facts"
                    : output is null ? "it returns nothing to state"
                    : !extraction.Emitted[index].Frame.HasNoLocals ? "it has locals"
                    : Unstepped(callee, extraction.Emitted[index], []);
                lean.UnoutlinedPath("  ", $"{callee.Name}'s body against the contract, since " +
                    reason);
            }
            lean.Line();
        }

        /// <summary>The reference and value parameters, width and store of a static callee whose body only
        /// stores one word argument through one reference argument of that word's width.</summary>
        (int Slot, int Value, int Width, string Lemma)? Stores(int index)
        {
            var callee = extraction.Methods[index];
            var stores = StoreBodySites(extraction, index);
            if (callee.HasThis || callee.ReturnType.FullName != "System.Void" || stores.Length != 4 ||
                !extraction.Emitted[index].Frame.HasNoLocals || stores[3].Site.OpCode.Code != Code.Ret) return null;
            var emitted = extraction.Emitted[index];
            if (emitted.ArgumentAt(stores[0].Pc) is not int reference || emitted.ArgumentAt(stores[1].Pc) is not int word ||
                !MethodArguments.Plain(callee, reference) || !MethodArguments.Plain(callee, word)) return null;
            if (callee.Parameters[reference].ParameterType is not ByReferenceType target ||
                ElementWidth(target.ElementType) is not { } width ||
                ElementWidth(callee.Parameters[word].ParameterType) != width) return null;
            var write = ScalarStore(emitted, stores[2].Pc, stores[2].Site, extraction.Architecture);
            return width is 4 or 8 && write is { } store && store.Width == width
                ? (reference, word, width, store.Lemma) : null;
        }

        /// <summary>Whether a callee without locals only computes, so one checked run steps its body.</summary>
        internal static bool Computes(Extraction extraction, int index)
        {
            var plainReturn = LeanEmitter.Narrow(extraction.Methods[index].ReturnType) is null;
            return extraction.Emitted[index].Frame.HasNoLocals &&
                Enumerable.Range(0, extraction.Emitted[index].InstructionCount)
                    .All(pc => extraction.Emitted[index].PureAt(pc, plainReturn));
        }

        /// <summary>The `Holds` proof of a callee of words that `Computes` or `Branches`, its inputs bound by
        /// `pattern` and named `arguments`: one stepped run, or a split on each test. A `kept` contract's
        /// `post` first states that the memory is as it was.</summary>
        internal static void WordCalleeProof(Writer lean, Extraction extraction, int index, string name,
            string pattern, string[] arguments, bool kept)
        {
            lean.Line($"  rintro {pattern} memory permitted");
            if (Branches(extraction, index))
            {
                var sides = 0;
                BranchedCallee(lean, extraction, index, name, arguments, 0, [], [], "  ", ref sides, kept);
                return;
            }
            ContractEvidence.Returns(lean, "  ", "");
            lean.Line("  case run => cil_checked_steps");
            if (kept) KeptPost(lean, "  ", name, "", "");
            else lean.Noted("  ", "case postcondition => sorry", $"{name}Contract.post of the returned value");
        }

        /// <summary>Whether a callee of words with no locals tests its arguments and returns a word or throws on
        /// each side, so its contract proof splits on each test and steps every returning side.</summary>
        internal static bool Branches(Extraction extraction, int index)
        {
            var callee = extraction.Methods[index];
            var plainReturn = LeanEmitter.Narrow(callee.ReturnType) is null;
            var emitted = extraction.Emitted[index];
            if (callee.HasThis || callee.Parameters.Any(parameter => ElementWidth(parameter.ParameterType) is null) ||
                callee.ReturnType.FullName == "System.Void" || ElementWidth(callee.ReturnType) is null ||
                !emitted.Frame.HasNoLocals) return false;
            var hasSplit = false;
            for (var pc = 0; pc < emitted.InstructionCount; pc++)
            {
                if (emitted.BranchAt(pc) is { } branch)
                {
                    hasSplit |= branch.Kind != ILOpCode.Br;
                    continue;
                }
                if (!Supported(pc)) return false;
                hasSplit |= emitted.StackCodeAt(pc) is Code.Throw;
            }
            return hasSplit;

            bool Supported(int pc) => emitted.StackCodeAt(pc) switch
            {
                Code.Ret => plainReturn,
                null when extraction.Emitted[index].ArgumentAt(pc) is int argument => MethodArguments.Plain(callee, argument),
                // The word stack ends at this throw before any path can use its object operand.
                Code.Ldnull =>
                    Throws.Analyze(callee).Operands.Contains(callee.Body.Instructions[pc]),
                Code.Throw or Code.Add or Code.Sub or Code.Mul or
                    Code.And or Code.Or or Code.Xor or Code.Nop => true,
                _ => extraction.Emitted[index].ConstantAt(pc) is { Width: 32 or 64 }
            };
        }

        /// <summary>The term a constant's operand is written as: its digits, or its bit-vector conversion.</summary>
        static string ConstantTerm((int Width, long Value, bool Numeral) constant) => constant.Numeral
            ? LeanText.Integer(constant.Value) : $"({LeanText.BitVecOfInt(constant.Width, constant.Value)})";

        /// <summary>The byte stride of a signed reference addition.</summary>
        static int? ReferenceStride(Code? operation, (ulong Stride, bool Signed)? displacement) =>
            displacement is { Signed: true, Stride: <= int.MaxValue } offset
                ? Convert.ToInt32(offset.Stride)
                : operation is Code.Add ? 1 : null;

        /// <summary>The operation reads an unsigned element of <paramref name="width"/> bytes.</summary>
        static bool ReadsWidth(Method emitted, int pc, Instruction site, string architecture, int width) =>
            emitted.StackCodeAt(pc) switch
        {
            null when emitted.ObjectAt(pc, Code.Ldobj) is { Signed: false } load => load.ScalarWidth == width,
            null when UnsafeModels.UnalignedStorage(site, "ReadUnaligned", architecture) is { } storage =>
                storage.FullName is not ("System.SByte" or "System.Int16") &&
                MetadataValidation.PrimitiveWidth(storage) == width,
            Code.Ldind_U1 => width == 1,
            Code.Ldind_U2 => width == 2,
            Code.Ldind_I4 or Code.Ldind_U4 => width == 4,
            Code.Ldind_I8 or Code.Ldind_I => width == 8,
            _ => false
        };

        /// <summary>A word a branching callee's walk holds: its term, its width in bits, and its value when it is
        /// a bare numeral.</summary>
        internal readonly record struct BranchWord(string Term, int Bits, long? Numeral = null);

        /// <summary>The contract proof of a branching callee from `pc`: a `by_cases` on each test, each returning
        /// side stepped with the tests' facts, and each throwing side closed from the precondition. A `kept`
        /// contract's `post` first states that the memory is as it was, which each returning side proves.
        /// </summary>
        internal static void BranchedCallee(Writer lean, Extraction extraction, int index, string name,
            string[] arguments, int pc, List<BranchWord> stack, List<(string Fact, string Text)> facts,
            string indent, ref int sides, bool kept)
        {
            var callee = extraction.Methods[index];
            var outline = extraction.Emitted[index];
            string Where() => facts.Count == 0 ? "" : " where " + string.Join(" and ", facts.Select(fact => fact.Text));
            while (true)
            {
                var op = outline.StackCodeAt(pc);
                if (extraction.Emitted[index].ArgumentAt(pc) is int argument && MethodArguments.Plain(callee, argument))
                {
                    var bits = 8 * ElementWidth(callee.Parameters[argument].ParameterType)!.Value;
                    stack.Add(new(arguments[argument], bits));
                }
                else if (extraction.Emitted[index].ConstantAt(pc) is { Width: 32 or 64 } constant)
                    stack.Add(new(ConstantTerm(constant), constant.Width, constant.Numeral ? constant.Value : null));
                else if (ArithmeticSymbol(op) is { } symbol)
                {
                    var right = stack[^1];
                    var left = stack[^2];
                    stack.RemoveRange(stack.Count - 2, 2);
                    stack.Add(new($"({left.Term} {symbol} {right.Term})", left.Bits));
                }
                else if (op is Code.Ret)
                {
                    var suffix = (++sides).ToString(System.Globalization.CultureInfo.InvariantCulture);
                    var steps = facts.Count == 0 ? "" : $" [{string.Join(", ", facts.Select(fact => fact.Fact))}]";
                    ContractEvidence.Returns(lean, indent, suffix);
                    lean.Line($"{indent}case run{suffix} => cil_checked_steps{steps}");
                    if (kept) KeptPost(lean, indent, name, suffix, Where());
                    else lean.Noted(indent, $"case postcondition{suffix} => sorry",
                        $"{name}Contract.post of the returned value{Where()}");
                    return;
                }
                else if (op is Code.Throw)
                {
                    lean.Comment(indent, $"`{callee.Name}` throws at " +
                        $"{ProofOutline.Location(callee, pc)}{Where()}, which its precondition must rule out");
                    lean.Line($"{indent}exfalso");
                    lean.Line($"{indent}cil_loop_obligation [{name}Contract]");
                    return;
                }
                else if (extraction.Emitted[index].BranchAt(pc) is { } test)
                {
                    var taken = test.Target;
                    if (test.Kind == ILOpCode.Br)
                    {
                        pc = taken;
                        continue;
                    }
                    var arity = Body.BranchOperands(test.Kind);
                    var operands = stack.TakeLast(arity).ToArray();
                    var rest = stack.Take(stack.Count - arity).ToList();
                    var terms = operands.Select(operand => new Body.Operand(operand.Term, operand.Numeral)).ToArray();
                    var (condition, takenWhenTrue) = Body.Test(test.Kind, terms, operands[0].Bits);
                    var fact = $"branch{facts.Count + 1}";
                    lean.Line($"{indent}by_cases {fact} : {condition}");
                    foreach (var holds in new[] { true, false })
                    {
                        var next = holds == takenWhenTrue ? taken : pc + 1;
                        var text = holds ? $"`{condition}`" : $"not `{condition}`";
                        lean.Noted(indent, "·", text);
                        BranchedCallee(lean, extraction, index, name, arguments, next, [.. rest],
                            [.. facts, (fact, text)], indent + "  ", ref sides, kept);
                    }
                    return;
                }
                pc++;
            }
        }

        /// <summary>A distinct binder for each parameter of a callee, its own name where Lean allows it.</summary>
        string[] Variables(IEnumerable<string> parameters)
        {
            var names = new Names(extraction.Naming);
            return [.. parameters.Select(parameter =>
                names.Claim(Reserved.Contains(parameter) ? null : parameter, "argument"))];
        }

        IEnumerable<(string Name, string Type)> EntryBinders =>
            (spec.Symbolic ? new[] { ("memory", "Memory") } : [])
            .Concat(spec.Parameters.Select(parameter => (parameter.Name, parameter.Lean)))
            .Concat(spec.Symbolic ? [("wellFormed", "memory.WellFormed")] : [])
            .Concat(SpanParameters.SelectMany(parameter => new[]
            {
                (parameter.Name + "Valid", $"{parameter.Name}.validate memory = .ok ()"),
                (parameter.Name + "Width", $"{parameter.Name}.width = {parameter.Width}"),
                (parameter.Mode, parameter.ModeStatement)
            }))
            .Concat(WordArrays.Select(array => (array.Name + "Valid", $"{array.Name}.validate memory = .ok ()")));

        void Entry(Writer lean)
        {
            var binders = EntryBinders.Select(binder => (binder.Name, binder.Type)).ToArray();
            var grouped = spec.Symbolic ? binders.Select(binder => $"({binder.Name} : {binder.Type})")
                : Grouped(binders);
            lean.Wrapped("bind_entry entry", grouped, ":= Extracted.method0");
            lean.Line($"  with {spec.ArgumentValues} from {(spec.Symbolic ? "memory" : "Memory.empty")}");
            lean.Line(spec.Symbolic ? "  allocating wellFormed" : "  allocating Memory.empty_wellFormed");
            var facts = SpanParameters.SelectMany(parameter => new[]
                { parameter.Name + "Valid", parameter.Name + "Width", parameter.Mode })
                .Concat(WordArrays.Select(array => array.Name + "Valid")).ToArray();
            if (facts.Length > 0) lean.Line($"  simplifying [{string.Join(", ", facts)}]");
            for (var index = 0; index < loops.Count; index++)
                lean.Line($"bind_loop loop{Suffix(index)} := Extracted.method0" +
                    (loops.Count > 1 ? $" [{index}]" : ""));
            lean.Line();
        }

        // A method handed a reference or an object may write caller memory, so its frame keeps a named footprint.
        bool Writes => spec.Framed || spec.Parameters.Any(parameter => parameter.Shape == ParameterShape.Reference) ||
            spec.Parameters.Any(parameter => parameter.Writable);
        const string Footprint = "List (Reference × Nat)";

        string StateBinders => string.Join(" ", (spec.Symbolic ? new[] { "(memory : Memory)" } : [])
            .Concat(Writes ? [$"(written : {Footprint})"] : [])
            .Concat(Homes.Length > 0 ? [$"({string.Join(" ", Homes)} : Reference)"] : []));

        string StateArguments(string memory) =>
            string.Join(" ", (spec.Symbolic ? new[] { memory } : []).Concat(Writes ? ["written"] : []).Concat(Homes));

        string StateType(string memory) => StateArguments(memory) is { Length: > 0 } arguments
            ? $"State {arguments}" : "State";

        string FrameArguments(Func<Component, string> view, string memory) =>
            string.Join(" ", (spec.Symbolic ? new[] { memory } : [])
                .Concat(components.Where(component => slots[component.Slot].Argument).Select(view)).Concat(Homes));

        List<string>[] headerParameters = [];

        /// <summary>Each slot's frame entry at the loop head, from the state values at `root`.</summary>
        string[] SlotTerms(string root) => slots.Select(slot => slot.Home is { } home
            ? $".bytes {(slot.Kind is LocalKind.Aggregate ? $"({slot.Kind.ToLean()})" : slot.Kind.ToLean())} {home}"
            : slot.Components[0].Part == Part.Object
            ? $".object (some {Projection(root, components.IndexOf(slot.Components[0]), components.Count)})"
            : $"{slot.Kind.ToLean()} " +
                $"(some {Projection(root, components.IndexOf(slot.Components[0]), components.Count)}.view)")
            .ToArray();

        void StateAndHeader(Writer lean)
        {
            if (Writes) spec.Footprint(lean);
            var described = string.Join(", ", components.Select(component => component.Part != Part.Span
                ? $"`{component.Name}`"
                : $"the {(component.Span!.Writable ? "unwritten" : "unread")} suffix of `{component.Name}`"));
            lean.Doc($"The loop's locals at its head: {described}.");
            lean.Line($"abbrev State{(StateBinders.Length > 0 ? " " + StateBinders : "")} :=");
            var project = (Component component) =>
                Projection("values", components.IndexOf(component), components.Count);
            var slotTerms = SlotTerms("values");
            var remembered = slots.Select(slot => slot.Components[0].Part switch
            {
                Part.Word => $"some ({ScalarConstructor(slot.Components[0].Width)} {project(slot.Components[0])})",
                Part.Field => $"some (.aggregate (Extracted.layout{slot.Layout}.encode [" + string.Join(", ",
                    slot.Components.Select(field => $"{ScalarConstructor(field.Width)} {project(field)}")) + "]))",
                _ => "none"
            }).ToArray();
            var kinds = string.Join(", ", slots.Select(slot => slot.Kind.ToLean()));
            lean.Wrapped($"  FrameState {(Writes ? "written" : "[]")} {Memory}", [$"[{kinds}]", ValuesType], "");
            var slotsUse = slotTerms.Any(term => term.Contains("values")) ? "values" : "_";
            var knownUse = remembered.Any(term => term.Contains("values")) ? "values" : "_";
            var slotsLine = $"    (fun {slotsUse} => [{string.Join(", ", slotTerms)}])";
            var knownLine = $"fun {knownUse} => [{string.Join(", ", remembered)}]";
            if (slotsLine.Length + 1 + knownLine.Length <= 100) lean.Line(slotsLine + " " + knownLine);
            else
            {
                lean.Line(slotsLine);
                lean.Line("    " + knownLine);
            }
            lean.Line();
            headerParameters = new List<string>[loops.Count];
            for (active = 0; active < loops.Count; active++) LoopHeader(lean);
            active = 0;
        }

        /// <summary>A zero-based sum over a whole array or a span's unread suffix.</summary>
        sealed record SumLoop(Parameter Source, Component Total, Component Position, string? Next = null)
        {
            internal bool Indexed => Position.Part == Part.Word;
        }

        SumLoop? sum;

        /// <summary>Recognize a single read and a unit advance under the matching length test.
        /// The same accumulator must start at zero, receive the sum and supply the return.</summary>
        SumLoop? DiscoverSum(PathState entry)
        {
            if (loops.Count != 1 || components.Count != 2 || callees.Count != 0 ||
                spec.Result is not { Boolean: false, Object: false, Array: false } result ||
                spec.Parameters.Any(parameter => parameter.Writable || parameter.Shape is not
                    (ParameterShape.WordArray or ParameterShape.Span or ParameterShape.Object or
                        ParameterShape.Scalar)))
                return null;
            var emitted = body.Method;
            var sites = StoreBodySites(extraction, 0).Where(op => op.Pc >= loop.Head).ToArray();
            int? Load(Instruction site) => InstructionOperands.LoadSlot(method, site, homes);
            int? Store(Instruction site) => InstructionOperands.StoreSlot(method, site, homes);
            if (sites is not [(null, var first, _), .. var iteration, (null, _, var latch),
                (null, var returned, _), (Code.Ret, _, _)] || latch != loop.Latch ||
                Load(first) is not int slot || Load(returned) != slot ||
                components.Any(component => component.Part is not (Part.Word or Part.Span) ||
                    component.Part == Part.Word && slots[component.Slot].Argument) ||
                components.SingleOrDefault(component => component.Slot == slot) is not { Part: Part.Word } total ||
                total.Width != result.Width || entry.State[components.IndexOf(total)] is not Number { Value: 0 })
                return null;
            var position = components.Single(component => component.Slot != slot);
            var initial = entry.State[components.IndexOf(position)];
            var test = body.BlockStart(latch);
            if (position is { Part: Part.Word, Width: 4 } && initial is Number { Value: 0 } &&
                emitted.BranchAt(latch)?.Kind == ILOpCode.Blt &&
                iteration is [var array, (null, var index, _), var read, (Code.Add, _, _), (null, var save, _),
                    (null, var advance, _), var one, (Code.Add, _, _), (null, var increment, _),
                    (null, var compare, var guard), var length, (Code.Ldlen, _, _), (Code.Conv_I4, _, _)] &&
                test == guard && emitted.ArgumentAt(array.Pc) is int argument &&
                emitted.ArgumentAt(length.Pc) == argument && Indexed.Contains(spec.Parameters[argument]) &&
                spec.Parameters[argument].Width == total.Width &&
                Arrays.Numeric(read.Op, method, read.Pc) is { Store: false, Signed: false } load &&
                load.Width == total.Width && Store(save) == slot && emitted.ConstantAt(one.Pc) == (32, 1L, true) &&
                Load(index) == position.Slot && Load(advance) == position.Slot &&
                Store(increment) == position.Slot && Load(compare) == position.Slot)
                return new(spec.Parameters[argument], total, position, names.Distinct(position.Name + "Next"));

            bool Address(Instruction site) => InstructionOperands.AddressSlot(method, site, homes) == position.Slot;
            var architecture = extraction.Architecture;
            if (!Writes && position.Span is { } source && source.Width == total.Width &&
                initial is SpanTerm span && span == EntrySpan(source) &&
                emitted.BranchAt(latch)?.Kind == ILOpCode.Brtrue &&
                iteration is [(null, var currentSpan, _), var zero, (null, var item, _), var element,
                    (Code.Add, _, _), (null, var store, _), (null, var rest, _), var count, (null, var slice, _),
                    (null, var update, _), (null, var remaining, var check), (null, var size, _)] &&
                test == check && Address(currentSpan) && Address(rest) && Address(remaining) &&
                Store(store) == slot && Store(update) == position.Slot &&
                emitted.ConstantAt(zero.Pc) == (32, 0L, true) && emitted.ConstantAt(count.Pc) == (32, 1L, true) &&
                Spans.MemberWidth(item, "get_Item", 1, architecture) == total.Width &&
                ReadsWidth(emitted, element.Pc, element.Site, architecture, total.Width) &&
                Spans.MemberWidth(slice, "Slice", 1, architecture) == total.Width &&
                Spans.MemberWidth(size, "get_Length", 0, architecture) == total.Width)
                return new(source, total, position);
            return null;
        }

        /// <summary>The accumulator and remaining work at an inferred sum's cutpoint.</summary>
        void SumDefinitions(Writer lean, SumLoop loopSum, List<string> binders)
        {
            var elements = loopSum.Source.ElementsName;
            var total = Projection("state.values", components.IndexOf(loopSum.Total), components.Count);
            var position = Projection("state.values", components.IndexOf(loopSum.Position), components.Count);
            lean.Quiet();
            lean.Doc(loopSum.Indexed ? "The index is in range and the accumulator sums the visited prefix."
                : "The accumulator and the unread suffix add up to the original sum.");
            lean.Wrapped("def invariant", binders, ": Prop :=");
            if (loopSum.Indexed)
            {
                lean.Line($"  {position}.toNat ≤ {elements}.length ∧");
                lean.Line($"    {total} = ({elements}.take {position}.toNat).foldl (· + ·) 0");
            }
            else lean.Line($"  {total} + {position}.values.sum = {elements}.sum");
            lean.Line();
            lean.Quiet();
            lean.Doc("The number of elements left to read.");
            lean.Wrapped("def measure", binders, ": Nat :=");
            lean.Line(loopSum.Indexed ? $"  {elements}.length - {position}.toNat"
                : $"  {position}.values.length");
            lean.Line();
        }

        /// <summary>Extend the prefix by the element just loaded, or remove the span head.</summary>
        static void SumStep(Writer lean, string indent, SumLoop loopSum)
        {
            if (!loopSum.Indexed)
            {
                lean.Line($"{indent}case invariant => simpa [invariant, BitVec.add_assoc] using holds");
                lean.Line($"{indent}case measure => simp [measure]");
                return;
            }
            var bound = loopSum.Source.Name + "Bound";
            lean.Line($"{indent}case invariant =>");
            lean.Line($"{indent}  dsimp only [invariant] at holds ⊢");
            lean.Line($"{indent}  refine ⟨by omega, ?_⟩");
            lean.Line($"{indent}  rw [{loopSum.Next}, List.take_add_one, List.getElem?_eq_getElem {bound},");
            lean.Line($"{indent}    List.foldl_append, ← holds.2]");
            lean.Line($"{indent}  simp");
            lean.Line($"{indent}case measure =>");
            lean.Line($"{indent}  simp only [measure]");
            lean.Line($"{indent}  omega");
        }

        /// <summary>The exit test and invariant identify the returned sum independently of the user's goal.</summary>
        static void SumExit(Writer lean, string indent, SumLoop loopSum)
        {
            if (!loopSum.Indexed)
            {
                lean.Line($"{indent}simp [invariant] at holds");
                return;
            }
            lean.Line($"{indent}dsimp only [invariant] at holds");
            lean.Line($"{indent}simp (disch := omega) only [BitVec.toInt_eq_toNat_of_lt, toInt_ofNat_of_lt] at guard");
            lean.Line($"{indent}rw [List.take_of_length_le (by omega)] at holds");
        }

        /// <summary>The cutpoint, invariant and measure of the active loop.</summary>
        void LoopHeader(Writer lean)
        {
            var suffix = Suffix(active);
            if (body.Method.BranchAt(loop.Latch) is not { Kind: not ILOpCode.Br } latch)
                throw Unsupported($"its loop at {Location(loop.Latch)} does not test a condition at its back edge");
            string Projected(Component component) =>
                Projection("state.values", components.IndexOf(component), components.Count);
            var state = Initial(component => component.Part switch
            {
                Part.Span => new SpanTerm(Projected(component) + ".view", "", "", false),
                Part.Object => new ObjectTerm(Projected(component)),
                _ => new Number(Projected(component), component.Width)
            });
            var operands = Guard(state);
            var stack = operands.AsEnumerable().Reverse().Select(operand => StackValue(operand, state)).ToArray();
            // A destructured array reaches the head only through its length.
            var candidates = spec.Parameters.Select(parameter => Indexed.Contains(parameter)
                ? (Name: parameter.Name + "Length", Lean: "Nat") : (parameter.Name, parameter.Lean)).ToArray();
            // A probe also binds a parameter here when a library name alone spells it, so that the name is refused.
            var naming = extraction.Naming;
            headerParameters[active] = candidates.Select(candidate => candidate.Name).Where(name => stack.Any(item =>
                Mentions(HeaderName, naming.Spelled(item), naming.Spelled(name)))).ToList();
            var binders = (spec.Symbolic ? new[] { "(memory : Memory)" } : [])
                .Concat(Grouped(candidates.Where(candidate => headerParameters[active].Contains(candidate.Name))))
                .Concat(Writes ? [$"(written : {Footprint})"] : [])
                .Concat(Homes.Length > 0 ? [$"({string.Join(" ", Homes)} : Reference)"] : [])
                .Append($"(state : {StateType("memory")})");
            lean.Comment("", $"The cutpoint is the loop's back-edge test at {Location(loop.Latch)}.");
            lean.Wrapped($"bind_cutpoint header{suffix}", binders, ":=");
            var mnemonic = latch.Kind.ToString().ToLowerInvariant();
            lean.Line($"  Extracted.method0 at loop{suffix}.latch matching (· matches .{mnemonic} _)");
            var frame = FrameArguments(component =>
                Projection("state.values", components.IndexOf(component), components.Count) + ".view", "memory");
            var entryFrame = $"entry.frame{(frame.Length > 0 ? " " + frame : "")}";
            // An object or span local's slot changes with each store, so the head names every slot from the state.
            if (slots.Any(slot => slot.Components[0].Part == Part.Object ||
                slot.Components[0].Part == Part.Span && !slot.Argument))
            {
                lean.Line($"  with {{ {entryFrame} with");
                lean.Line($"      locals := [{string.Join(", ", SlotTerms("state.values"))}] }},");
                lean.Wrapped("   ", [$"[{string.Join(", ", stack)}],", "state.memory"], "");
            }
            else lean.Wrapped($"  with {entryFrame},", [$"[{string.Join(", ", stack)}],", "state.memory"], "");
            lean.Line();
            var implicitBinders = string.Join(" ", (spec.Symbolic ? new[] { "{memory : Memory}" } : [])
                .Concat(Writes ? [$"{{written : {Footprint}}}"] : [])
                .Concat(Homes.Length > 0 ? [$"{{{string.Join(" ", Homes)} : Reference}}"] : []));
            var explicitBinders = Grouped(spec.Binders).ToList();
            if (implicitBinders.Length > 0) explicitBinders.Add(implicitBinders);
            explicitBinders.Add($"(state : {StateType("memory")})");
            if (sum is not null)
            {
                SumDefinitions(lean, sum, explicitBinders);
                return;
            }
            var ordinal = active + 1;
            lean.Quiet();
            lean.Doc(loops.Count == 1 ? "Replace with what holds at every loop head."
                : $"Replace with what holds at every head of loop {ordinal}, tested at {Location(loop.Latch)}.");
            lean.Wrapped($"def invariant{suffix}", explicitBinders, ": Prop := sorry");
            lean.Line();
            lean.Quiet();
            lean.Doc(loops.Count == 1 ? "Replace with a quantity each iteration decreases."
                : $"Replace with a quantity each iteration of loop {ordinal} decreases.");
            lean.Wrapped($"def measure{suffix}", explicitBinders, ": Nat := sorry");
            lean.Line();
        }

        /// <summary>The word an unsigned `width`-byte field holding `term` loads as.</summary>
        static string NarrowRead(string term, int width) => $"({Operand(term)}.setWidth {8 * width}).setWidth 32";

        /// <summary>A value the outline cannot write as a term, named for the hole that meets it.</summary>
        static string Unnamed(Value value) => value switch
        {
            Unknown unknown => unknown.What,
            Element => "a span element before it is loaded",
            SpanLengthValue => "a span length outside the loop test",
            LocalAddressValue or LocalValue => "a struct local as a whole",
            ReferenceArgument reference => $"the reference `{reference.Name}`",
            SpanArgument span => $"the span `{span.Span.Name}`",
            SpannedArray over => $"a span over the array `{over.Array.Name}`",
            _ => "a value the outline cannot name"
        };

        string StackValue(Value operand, PathState state) => operand switch
        {
            Number number => number.Stacked ?? $".scalar ({ScalarConstructor(number.Width)} {number.Term})",
            ObjectTerm reference => $".object {reference.Term}",
            SpanLengthValue length =>
                $".scalar (.i32 (BitVec.ofNat 32 {((SpanTerm)state.State[length.Component]).View}.length))",
            _ => throw Unsupported($"the loop test at {Location(loop.Latch)} reads a value the outline cannot name")
        };

        PathState Initial(Func<Component, object> value) => new()
        {
            Pc = body.BlockStart(loop.Latch), GoalPc = loop.Latch, State = components.Select(value).ToArray()
        };

        /// <summary>The operands of the loop test, evaluated over the test's block from `state`.</summary>
        List<Value> Guard(PathState state)
        {
            while (state.Pc < loop.Latch)
                if (Step(state) != Event.Continue)
                    throw Unsupported(
                        $"the loop test at {Location(loop.Latch)} is not a straight block ({stopReason})");
            var arity = body.Method.BranchAt(loop.Latch) is { Kind: ILOpCode.Brfalse or ILOpCode.Brtrue } ? 1 : 2;
            if (state.Stack.Count != arity)
                throw Unsupported($"the loop test at {Location(loop.Latch)} uses values from before its block");
            if (state.Stack is [Number left, Number right] && left.Width != right.Width)
                throw Unsupported($"its loop at {Location(loop.Latch)} tests operands of different widths at " +
                    "its back edge, which the outline does not step");
            return state.Stack;
        }

        void Proof(Writer lean, PathState entry, string? entryProblem)
        {
            // A caller object's allocation lies below the frame's watermark, which carrying its facts needs.
            foreach (var instance in spec.Objects) lean.Line($"  have {instance.Name}Old := {instance.Name}Live.old");
            foreach (var parameter in SpanParameters)
                if (parameter.Writable)
                {
                    lean.Line($"  have {parameter.Name}Checked : WritableSpan initial (footprint {spec.Arguments})");
                    lean.Line($"      {parameter.Name} {parameter.Width} {parameter.Name}.length :=");
                    lean.Line($"    ⟨{parameter.Name}Valid, {parameter.Mode}, {parameter.Name}Width, rfl, " +
                        $"{parameter.Name}Authority⟩");
                }
                else
                {
                    lean.Line($"  have {parameter.Name}Checked : CheckedSpan initial {parameter.Name} " +
                        $"{parameter.Width} false");
                    lean.Line($"      {parameter.ElementsName} := ⟨{parameter.Name}Valid, {parameter.Mode}, " +
                        $"{parameter.Name}Contents⟩");
                }
            foreach (var array in spanned)
            {
                var view = $"({array.Name}.span {(array.Writable ? "true" : "false")})";
                if (array.Writable)
                    lean.Wrapped($"  have {array.Name}Checked : WritableSpan initial (footprint {spec.Arguments})",
                        [view, $"{array.Width} {array.Name}.length :=", "WritableSpan.of_array",
                            $"{array.Name}Valid {array.Name}Type {array.Name}Authority"], "");
                else
                    lean.Wrapped($"  have {array.Name}Checked : CheckedSpan initial {view} {array.Width} false",
                        [$"{array.ElementsName} :=", "CheckedSpan.of_array", $"{array.Name}Valid",
                            $"{array.Name}Contents false"], "");
            }
            var entryArguments = (spec.Symbolic ? new[] { "initial" } : []).Concat(spec.Parameters.Select(p => p.Name))
                .Concat(spec.Symbolic ? ["wellFormed"] : [])
                .Concat(SpanParameters.SelectMany(parameter => new[]
                {
                    parameter.Name + "Valid",
                    parameter.Name + (parameter.Writable ? "Width" : "Contents.elementWidth"), parameter.Mode
                }))
                .Concat(WordArrays.Select(array => array.Name + "Valid"));
            var pattern = Homes.Concat(["entered", "enter"]);
            lean.Wrapped($"  obtain ⟨{string.Join(", ", pattern)}⟩ :=", ["entry.checked", .. entryArguments], "");
            lean.Line("  have setup := enter.setup");
            lean.Line("  have entryFrame := enter.frame");
            foreach (var array in Indexed) Destructure(lean, array);
            var formed = spec.Parameters.SelectMany(parameter => parameter.Shape switch
            {
                ParameterShape.Reference => new[] { parameter.Name + "Form" },
                ParameterShape.Span or ParameterShape.WordArray => [parameter.Name + "Valid"],
                ParameterShape.Object => [parameter.Name + "Live.formed"],
                _ => []
            });
            // An array argument's check does not close by the `cil_checked` equations alone.
            var checkedArguments = !spec.Symbolic ? "rfl"
                : WordArrays.Any() ? $"(by cil_checked_side [{string.Join(", ", formed)}])"
                : "(by simp [cil_checked" + string.Concat(formed.Select(fact => ", " + fact)) + "])";
            lean.Wrapped("  refine invoke_loop_satisfies", ["Extracted.program_method0", checkedArguments, "setup",
                HeaderTerm(),
                $"(invariant {Arguments})", $"(measure {Arguments})", "(fun start => ?_)", "?_"], "");
            lean.Wrapped("  · have entryFrame := entryFrame", [Writes ? $"(footprint {Arguments})" : "[]"], "");
            if (entryProblem is null) EntryPath(lean, entry);
            else lean.UnoutlinedPath("    ", entryProblem);
            Iteration(lean, "  ");
        }

        PathState EntryState() => new()
        {
            Pc = 0, GoalPc = 0, State = components.Select(component => component.Part switch
            {
                Part.Span when slots[component.Slot].Argument => EntrySpan(component.Span!),
                Part.Span => new Unknown($"the span local `{component.Name}` before it is assigned"),
                Part.Object => new ObjectTerm(".null"),
                _ => (object)new Number("0", component.Width, Value: 0)
            }).ToArray(),
            // Each step reading an array's length checks the array, valid in the entry's memory.
            Facts = [.. Indexed.Select(array => array.Name + "Valid")]
        };

        /// <summary>The suffix a span argument, or the span over a whole array argument, starts as: all of it, with
        /// the checked fact the proof states before the loop.</summary>
        static SpanTerm EntrySpan(Parameter source)
        {
            var view = source.Shape == ParameterShape.WordArray
                ? $"({source.Name}.span {(source.Writable ? "true" : "false")})" : source.Name;
            return new(view, source.Writable ? source.Name + ".length" : source.ElementsName, source.Name + "Checked",
                false, Written: source.Writable);
        }

        /// <summary>Name an array argument's base, length and element type, with the facts its accesses need: a
        /// null array is the precondition's to exclude, since `ldlen` of it throws.</summary>
        void Destructure(Writer lean, Parameter array)
        {
            var name = array.Name;
            var storage = $"(ArrayView.storage {Destructured(array)})";
            lean.Line($"  rcases {name} with ⟨_ | {name}Base, {name}Length, {name}ElementType⟩");
            lean.Noted("  ", "·", $"a null `{name}` throws at its length, which Precondition rules out");
            lean.Line("    exfalso");
            lean.Line("    first");
            lean.Line("    | cil_loop_obligation [Precondition]");
            lean.Line($"    | fail \"Precondition must exclude null: `{name}.reference ≠ .null`\"");
            lean.Line($"  simp only at {name}Type");
            lean.Line($"  subst {name}Type");
            // A valid array is shorter than `2 ^ 31`, so its signed bound test reads as unsigned.
            lean.Wrapped($"  have {name}Short : {name}Length < 2 ^ 31 :=",
                ["SpanView.length_bounded", "_", "initial", name + "Valid"], "");
            if (array.Writable)
            {
                lean.Line($"  have {name}Below : {name}Base.allocation < initial.nextIdentity :=");
                lean.Line($"    SpanView.allocation_below (view := {storage}) {name}Valid wellFormed rfl");
                return;
            }
            lean.Line($"  have {name}Count : {name}Length = {array.ElementsName}.length := {name}Contents.length");
            lean.Wrapped($"  have {name}Checked : CheckedSpan initial",
                [storage, $"{array.Width} true {array.ElementsName} :="], "");
            lean.Line($"    ⟨{name}Valid, rfl, {name}Contents⟩");
        }

        /// <summary>An iteration of the active loop from its head, at `indent`.</summary>
        void Iteration(Writer lean, string indent)
        {
            lean.Line($"{indent}rintro ⟨{Pattern()}, current, frame⟩ holds recurse");
            lean.Comment(indent, "`holds` is the invariant at this loop head and `assumed` " +
                "the Precondition; each side below names the test it took, such as `guard`.");
            var iteration = Initial(component => component.Part switch
            {
                Part.Span => new SpanTerm(component.Name + "View", component.Name + "Remaining",
                    component.Name + "Span", true, Written: component.Span!.Writable),
                Part.Object => new ObjectTerm(component.Name),
                _ => new Number(component.Name, component.Width)
            });
            // An object stays live through the loop; the loop tactics read that it forms from this fact and
            // carry it across each store.
            foreach (var instance in spec.Objects)
                lean.Line($"{indent}have {instance.Name}Now := {instance.Name}Live.after_confined frame.confined");
            Guard(iteration);
            Branch(lean, iteration, indent, "guard");
        }

        /// <summary>The active loop's cutpoint applied to the caller's memory, its parameters, footprint and homes.
        /// </summary>
        string HeaderTerm()
        {
            var arguments = (spec.Symbolic ? new[] { "initial" } : []).Concat(headerParameters[active])
                .Concat(Writes ? [$"(footprint {Arguments})"] : []).Concat(Homes).ToArray();
            return arguments.Length == 0 ? $"header{Suffix(active)}"
                : $"(header{Suffix(active)} {string.Join(" ", arguments)})";
        }

        /// <summary>Leave the active loop at the next loop's test: reach that loop's first head through
        /// `loop_terminates_then`, then walk an iteration of it, which returns or chains on in turn.</summary>
        void Chain(Writer lean, PathState state, string indent)
        {
            if (Values(state) is not { } values)
            {
                Hole(lean, indent, state, $"the next loop's first state holds {stopReason}");
                return;
            }
            var previous = active;
            active++;
            var suffix = Suffix(active);
            lean.Wrapped($"{indent}refine loop_terminates_then", [HeaderTerm(), $"(invariant{suffix} {Arguments})",
                $"(measure{suffix} {Arguments})", $"(fun start{suffix} => ?_)", "?_"], "");
            lean.Line($"{indent}· cil_loop_recurse start{suffix} {values}{Facts(state)}");
            lean.Noted(indent + "  ", "case invariant => sorry",
                $"invariant{suffix} at loop {active + 1}'s first head");
            Iteration(lean, indent);
            active = previous;
        }

        string Pattern()
        {
            var parts = components.Select(component => component.Part == Part.Span
                ? $"⟨{component.Name}View, {component.Name}Remaining, {component.Name}Span⟩"
                : component.Name).ToArray();
            return parts.Length == 1 ? parts[0] : "⟨" + string.Join(", ", parts) + "⟩";
        }

        /// <summary>Evaluate the entry once for both invariant discovery and the emitted first head.</summary>
        string? AdvanceEntry(PathState state)
        {
            while (state.Pc != loop.Latch)
            {
                var pc = state.Pc;
                var happened = Step(state);
                if (happened == Event.Continue) continue;
                var what = happened == Event.Stop ? stopReason : $"a branch or call at {Location(pc)}";
                return $"the entry path meets {what}; step it to the loop by hand";
            }
            return null;
        }

        void EntryPath(Writer lean, PathState state)
        {
            if (Values(state) is not { } values)
            {
                lean.UnoutlinedPath("    ",
                    $"the first loop state holds {stopReason}; step the entry to the loop by hand");
                return;
            }
            foreach (var array in spanned.Where(array => state.Facts.Contains(array.Name + "Spanned")))
            {
                var mode = array.Writable ? "true" : "false";
                lean.Wrapped($"    have {array.Name}Spanned :=", [$"step_arraySpan_whole (writable := {mode})",
                    array.Name + "Type", $"(entryFrame.caller_array_valid wellFormed {array.Name}Valid)"], "");
            }
            lean.Line($"    cil_loop_recurse start {values}{Facts(state)}");
            if (sum is not null) lean.Line("    case invariant => simp [invariant]");
            else lean.Noted("    ", "case invariant => sorry", "invariant at the first loop head");
        }

        string? Values(PathState state)
        {
            var parts = new List<string>();
            foreach (var value in state.State)
                switch (value)
                {
                    case Number { Narrow: false } or Number { Literal: true }:
                        parts.Add(((Number)value).Term);
                        break;
                    case SpanTerm span:
                        parts.Add($"⟨{Unwrapped(span.View)}, {span.Remaining}, {span.Checked}⟩");
                        break;
                    case ObjectTerm reference:
                        parts.Add(reference.Term);
                        break;
                    default:
                        stopReason = value is Unknown unknown ? unknown.What : "a narrow struct field";
                        return null;
                }
            return parts.Count == 1 ? parts[0] : "(" + string.Join(", ", parts.Select(Unwrapped)) + ")";
        }

        // `(a + b)` inside a tuple needs no parentheses of its own.
        static string Unwrapped(string term) => term.StartsWith('(') && term.EndsWith(')') && !term.Contains(", ")
            ? term[1..^1] : term;

        string Facts(PathState state) => state.Facts.Count == 0 ? "" : $" [{string.Join(", ", state.Facts)}]";

        void Hole(Writer lean, string indent, PathState state, string what) =>
            lean.UnoutlinedPath(indent, $"{what}; step on by hand from {Location(state.GoalPc)}");

        void Walk(Writer lean, PathState state, string indent)
        {
            while (true)
            {
                if (state.Pc == loop.Latch)
                {
                    if (Values(state) is not { } values)
                    {
                        Hole(lean, indent, state, $"the next loop state holds {stopReason}");
                        return;
                    }
                    if (sum is { Indexed: true })
                    {
                        lean.Line($"{indent}have {sum.Next} : ({sum.Position.Name} + 1).toNat = " +
                            $"{sum.Position.Name}.toNat + 1 := by");
                        lean.Line($"{indent}  simp [BitVec.toNat_add]");
                        lean.Line($"{indent}  omega");
                    }
                    lean.Line($"{indent}cil_loop_recurse recurse {values}{Facts(state)}");
                    if (sum is not null)
                    {
                        SumStep(lean, indent, sum);
                        return;
                    }
                    lean.Noted(indent, "case invariant => sorry", $"invariant again at the loop head");
                    lean.Noted(indent, "case measure => sorry", $"measure decreases over this iteration");
                    return;
                }
                if (active + 1 < loops.Count && state.Pc == loops[active + 1].Latch)
                {
                    Chain(lean, state, indent);
                    return;
                }
                var pc = state.Pc;
                current = lean;
                currentIndent = indent;
                var happened = Step(state);
                current = null;
                switch (happened)
                {
                    case Event.Continue:
                        continue;
                    case Event.Stop:
                        Hole(lean, indent, state, stopReason);
                        return;
                    case Event.Return:
                        lean.Line($"{indent}cil_loop_finish{Facts(state)}");
                        if (sum is not null) SumExit(lean, indent, sum);
                        spec.Postcondition(lean, indent, $"Postcondition at the return at {Location(pc)}");
                        return;
                    case Event.Call:
                        if (!EnterCall(lean, state, indent, pc)) return;
                        continue;
                    case Event.Branch:
                        Branch(lean, state, indent, $"branch{++branches}");
                        return;
                }
            }
        }

        bool EnterCall(Writer lean, PathState state, string indent, int pc)
        {
            var call = body.Method.CallAt(pc) ?? throw new InvalidOperationException("Expected a call at this site");
            var callee = call.Method;
            var count = call.Arguments;
            var arguments = state.Stack.TakeLast(count).ToArray();
            state.Stack.RemoveRange(state.Stack.Count - count, count);
            var stores = Stores(callee) is not null;
            var spanStores = SpanStores(extraction, callee) is not null;
            // A span is lent only from the iteration's first memory, at which `frame` holds.
            SpanTerm? Lent(Value argument) => argument is LocalValue local && spanStores && !state.Moved &&
                state.State[components.IndexOf(slots[local.Slot].Components[0])] is SpanTerm
                    { Written: true, Head: not null } span ? span : null;
            bool Named(Value argument) => argument is Number { Narrow: false } or ReferenceArgument ||
                argument is AddedReference && stores || Lent(argument) is not null;
            string Passed(Value argument) =>
                argument is LocalValue local && slots[local.Slot].Components[0] is { Part: Part.Span } component
                    ? $"the span `{component.Name}`, which it lends only to a callee storing the first element of " +
                        "a nonempty written span, before any other store of the iteration"
                    : Unnamed(argument);
            if (state.Called || !arguments.All(Named))
            {
                Hole(lean, indent, state, state.Called
                    ? $"a second call at {Location(pc)}, whose input depends on the first call's state"
                    : $"the call at {Location(pc)} passes " + Passed(arguments.First(argument => !Named(argument))));
                return false;
            }
            // An element a storing callee writes is named with its side conditions, which close its precondition.
            var elementFacts = new List<string>();
            (current, currentIndent) = (lean, indent);
            var terms = arguments.Select(argument => argument switch
            {
                Number number => number.Term,
                ReferenceArgument reference => reference.Name,
                AddedReference added => ElementSlot(added, elementFacts, caller: true),
                LocalValue => Lent(argument)!.View,
                _ => throw new InvalidOperationException("unnamed argument")
            }).ToArray();
            current = null;
            state.Facts.AddRange(elementFacts);
            var lent = arguments.Where(argument => Lent(argument) is not null).Cast<LocalValue>()
                .Select(local => (slots[local.Slot].Components[0].Name, Span: Lent(local)!)).ToArray();
            // The lent span's bytes lie in the frame's footprint and below its watermark, the call's side conditions.
            foreach (var (spanName, span) in lent)
            {
                lean.Line($"{indent}have {spanName}Covered := {span.Checked}.covered");
                lean.Line($"{indent}have {spanName}Below := {span.Checked}.below wellFormed");
            }
            var input = terms.Length switch { 0 => "()", 1 => terms[0]!, _ => "(" + string.Join(", ", terms) + ")" };
            if (state.GoalPc != pc) lean.Line($"{indent}cil_loop_advance{Facts(state)}");
            // The frame's footprint is a definition the call's side condition unfolds to find the callee's.
            var unfolded = spec.Framed && !spec.Parameters.Any(parameter => parameter.Shape == ParameterShape.Reference)
                ? [.. state.Facts, "footprint"] : state.Facts;
            var facts = unfolded.Count == 0 ? "" : $" [{string.Join(", ", unfolded)}]";
            // The output keeps its name, so the next loop state may name it whatever the postcondition says.
            var keeping = extraction.Methods[callee].ReturnType.FullName != "System.Void" ? "keeping " : "";
            lean.Line($"{indent}cil_loop_call {keeping}{callees[callee]}_holds {input}{facts}");
            if (lent.Length == 1)
                lean.Line($"{indent}case precondition => exact ⟨{lent[0].Span.Head}, " +
                    $"{lent[0].Span.Checked}.lend wellFormed frame⟩");
            else if (elementFacts.Count == 0)
                lean.Noted(indent, "case precondition => sorry",
                    $"{extraction.Methods[callee].Name}'s precondition at this call");
            if (extraction.Methods[callee].ReturnType.FullName != "System.Void")
                state.Stack.Add(new Number("output", ElementWidth(extraction.Methods[callee].ReturnType)!.Value));
            state.Called = true;
            state.Pc = pc + 1;
            state.GoalPc = pc + 1;
            return true;
        }

        /// <summary>Split the goal on the test at `state.Pc`, its operands on the stack, and walk each side.</summary>
        void Branch(Writer lean, PathState state, string indent, string fact)
        {
            var pc = state.Pc;
            var jump = body.Method.BranchAt(pc) ??
                throw new InvalidOperationException("Expected a branch at this site");
            var target = jump.Target;
            var zero = jump.Kind == ILOpCode.Brfalse;
            var nonzero = jump.Kind == ILOpCode.Brtrue;
            var unary = zero || nonzero;
            var operands = state.Stack.TakeLast(unary ? 1 : 2).ToArray();
            state.Stack.RemoveRange(state.Stack.Count - operands.Length, operands.Length);
            state.GoalPc = pc;
            PathState Side(int next, string? known)
            {
                var side = state.Copy();
                side.Pc = next;
                if (known is not null) side.Facts.Add(known);
                return side;
            }
            if (unary && operands[0] is SpanLengthValue length && state.State[length.Component] is SpanTerm
                { Caseable: true } span)
            {
                var name = components[length.Component].Name;
                var empty = Side(zero ? target : pc + 1, null);
                var cons = Side(zero ? pc + 1 : target, null);
                cons.Obtained.Clear();
                lean.Line($"{indent}cases {span.Remaining} with");
                // A written span splits on its length; its elements are never read.
                if (span.Written)
                {
                    var rest = name + "Rest";
                    empty.State[length.Component] = span with { Remaining = "0", Caseable = false };
                    cons.State[length.Component] = span with { Remaining = $"({rest} + 1)", Caseable = false,
                        Head = rest, Tail = rest };
                    lean.Line($"{indent}| zero =>");
                    Walk(lean, empty, indent + "  ");
                    lean.Line($"{indent}| succ {rest} =>");
                    Walk(lean, cons, indent + "  ");
                    return;
                }
                var head = name + "Head";
                var tail = name + "Tail";
                empty.State[length.Component] = span with { Remaining = "[]", Caseable = false };
                cons.State[length.Component] = span with { Remaining = $"({head} :: {tail})", Caseable = false,
                    Head = head, Tail = tail };
                lean.Line($"{indent}| nil =>");
                Walk(lean, empty, indent + "  ");
                lean.Line($"{indent}| cons {head} {tail} =>");
                Walk(lean, cons, indent + "  ");
                return;
            }
            if (unary && operands[0] is Number { Literal: true } literal)
            {
                var truth = literal.Value != 0;
                state.Pc = nonzero == truth ? target : pc + 1;
                Walk(lean, state, indent);
                return;
            }
            if (unary && operands[0] is ObjectTerm reference)
            {
                NullTest(lean, state, indent, reference.Term, nonzero ? target : pc + 1,
                    nonzero ? pc + 1 : target);
                return;
            }
            // Identity of two object references: the object locals and caller instances the walk names.
            var identities = operands.Select(operand => operand switch
            {
                ObjectTerm term => term.Term,
                ReferenceArgument argument when spec.Parameters.Any(parameter => parameter.Name == argument.Name &&
                    parameter.Shape == ParameterShape.Object) => $"(.address {argument.Name})",
                _ => null
            }).ToArray();
            if (jump.Kind is ILOpCode.Beq or ILOpCode.Bne_un && identities.All(term => term is not null))
            {
                var (identity, equalTaken) =
                    Body.Test(jump.Kind, [new($"({identities[0]} : ManagedReference)"), new(identities[1]!)], 64);
                var same = Side(equalTaken ? target : pc + 1, fact);
                var different = Side(equalTaken ? pc + 1 : target, fact);
                lean.Line($"{indent}by_cases {fact} : {identity}");
                lean.Noted(indent, "·", Describe(same.Pc));
                Walk(lean, same, indent + "  ");
                lean.Noted(indent, "·", Describe(different.Pc));
                Walk(lean, different, indent + "  ");
                return;
            }
            if (operands.FirstOrDefault(operand => operand is not Number { Narrow: false }) is { } unnamed)
            {
                Hole(lean, indent, state, $"the test at {Location(pc)} reads {Unnamed(unnamed)}");
                return;
            }
            if (operands.Cast<Number>().Any(number => number.Width != ((Number)operands[0]).Width))
            {
                Hole(lean, indent, state, $"the test at {Location(pc)} reads operands of different widths");
                return;
            }
            var terms = operands.Select(operand => (Number)operand)
                .Select(number => new Body.Operand(number.Term, number.Value)).ToArray();
            var (condition, takenWhenTrue) = Body.Test(jump.Kind, terms, 8 * ((Number)operands[0]).Width);
            var holds = Side(takenWhenTrue ? target : pc + 1, fact);
            var fails = Side(takenWhenTrue ? pc + 1 : target, fact);
            lean.Line($"{indent}by_cases {fact} : {condition}");
            lean.Noted(indent, "·", Describe(holds.Pc));
            Walk(lean, holds, indent + "  ");
            lean.Noted(indent, "·", Describe(fails.Pc));
            Walk(lean, fails, indent + "  ");
        }

        /// <summary>Split the goal on whether the object local holding `term` is null and walk each side; the
        /// instance it may hold is live only by a fact the author proves.</summary>
        void NullTest(Writer lean, PathState state, string indent, string term, int present, int absent)
        {
            PathState Side(int next, string value)
            {
                var side = state.Copy();
                side.Pc = next;
                for (var index = 0; index < side.State.Length; index++)
                    if (side.State[index] is ObjectTerm held && held.Term == term)
                        side.State[index] = new ObjectTerm(value);
                return side;
            }
            if (term == ".null")
            {
                Walk(lean, Side(absent, term), indent);
                return;
            }
            // The liveness hole names the loop head's memory, which a call or a store replaces.
            if (!VariableName.IsMatch(extraction.Naming.Spelled(term)) || state.Called || state.Moved)
            {
                Hole(lean, indent, state,
                    $"the null test at {Location(state.Pc)} of an object the outline cannot name");
                return;
            }
            var instance = term + "Object";
            var live = Side(present, $"(.address {instance})");
            lean.Line($"{indent}cases {term} with");
            lean.Line($"{indent}| null =>");
            Walk(lean, Side(absent, ".null"), indent + "  ");
            lean.Line($"{indent}| address {instance} =>");
            lean.Noted(indent + "  ", $"have {instance}Live : LiveObject current {instance} := sorry",
                $"`{term}` holds a live instance");
            Walk(lean, live, indent + "  ");
        }

        string Describe(int pc) => pc == loop.Head ? "another iteration"
            : pc < loop.Head || pc > loop.Latch ? $"leaves the loop at {Location(pc)}" : $"continues at {Location(pc)}";

        /// <summary>Evaluate the operation at `state.Pc`, advancing it unless the walk must act.</summary>
        Event Step(PathState state)
        {
            var op = body.Method.StackCodeAt(state.Pc);
            var site = method.Body.Instructions[state.Pc];
            var scalarStore = ScalarStore(body.Method, state.Pc, site, extraction.Architecture);
            var displacement = op is null ? UnsafeModels.Offset(site, extraction.Architecture) : null;
            var stack = state.Stack;
            Value Pop()
            {
                if (stack.Count == 0) return new Unknown("a value from before this path");
                var top = stack[^1];
                stack.RemoveAt(stack.Count - 1);
                return top;
            }
            Event Stop(string reason, bool showInstruction = false)
            {
                stopReason = StopAt(method, state.Pc, reason, showInstruction);
                return Event.Stop;
            }
            if (op is null && InstructionOperands.LoadSlot(method, site, homes) is int loaded)
            {
                var slot = slots[loaded];
                var first = components.IndexOf(slot.Components[0]);
                stack.Add(slot.Components[0].Part is Part.Word or Part.Object ? (Value)state.State[first]
                    : new LocalValue(slot.Index));
            }
            else if (op is null && InstructionOperands.StoreSlot(method, site, homes) is int assigned)
            {
                var slot = slots[assigned];
                var first = components.IndexOf(slot.Components[0]);
                var value = Pop();
                state.Moved = true;
                if (slot.Components[0].Part == Part.Word && value is Number or Unknown)
                    state.State[first] = value;
                else if (slot.Components[0].Part == Part.Span && value is Sliced sliced &&
                    state.State[sliced.Component] is SpanTerm { Tail: { } tail } span)
                {
                    var name = components[sliced.Component].Name;
                    state.State[first] = new SpanTerm(name + "Sliced", tail, name + "Next", false,
                        Written: span.Written);
                }
                else if (slot.Components[0].Part == Part.Object && value is ObjectTerm)
                    state.State[first] = value;
                else if (slot.Components[0].Span is { } source &&
                    (value is SpanArgument copied && copied.Span == source ||
                        value is SpannedArray spannedArray && spannedArray.Array == source))
                    state.State[first] = EntrySpan(source);
                else return Stop("a store of a value the outline cannot name");
            }
            else if (body.Method.ArgumentAt(state.Pc) is int argument && MethodArguments.Plain(spec.Method, argument))
            {
                var parameter = spec.Parameters[argument];
                stack.Add(parameter.Shape switch
                {
                    ParameterShape.Scalar => new Number(parameter.Name, parameter.Width),
                    ParameterShape.Reference or ParameterShape.Object => new ReferenceArgument(parameter.Name),
                    ParameterShape.WordArray => new WordArrayArgument(parameter),
                    _ => new SpanArgument(parameter)
                });
            }
            // The span a local takes over a whole array argument before the loop, on the entry path, where the
            // entry frame carries the array's validity past the frame's allocations.
            else if (op is null && stack.Count > 0 &&
                stack[^1] is WordArrayArgument { Array: var whole } && spanned.Contains(whole) &&
                Spans.ArrayView(site, extraction.Architecture, wholeOnly: true) is { } view &&
                view.Writable == whole.Writable && view.Element == whole.Element)
            {
                stack.RemoveAt(stack.Count - 1);
                stack.Add(new SpannedArray(whole));
                state.Facts.Add(whole.Name + "Spanned");
            }
            else if (body.Method.ConstantAt(state.Pc) is { Width: 32 or 64 } constant)
            {
                var width = constant.Width == 64 ? 8 : 4;
                stack.Add(new Number(ConstantTerm(constant), width, Value: constant.Numeral ? constant.Value : null));
            }
            else if (ReferenceStride(op, displacement) is int stride && current is not null &&
                !state.Called && stack.Count >= 2 &&
                stack[^1] is Number { Width: 4, Narrow: false } referenceIndex &&
                stack[^2] is ReferenceArgument reference &&
                spec.Parameters.Any(parameter => parameter.Name == reference.Name &&
                    parameter.Shape == ParameterShape.Reference))
            {
                stack.RemoveRange(stack.Count - 2, 2);
                stack.Add(new AddedReference(reference.Name, referenceIndex.Term, stride));
            }
            else if (op is Code.Add && stack.Count >= 2 &&
                (stack[^1] is ReferenceArgument or AddedReference ||
                    stack[^2] is ReferenceArgument or AddedReference))
                return Stop("a reference addition other than a reference argument followed by a 32-bit index " +
                    "before a call in the iteration");
            else if (ArithmeticSymbol(op) is { } symbol)
            {
                var right = Pop();
                var left = Pop();
                if (left is Number { Narrow: false } a && right is Number { Narrow: false } b && a.Width == b.Width)
                    stack.Add(new Number($"({a.Term} {symbol} {b.Term})", a.Width));
                else stack.Add(new Unknown("arithmetic on a value the outline cannot name"));
            }
            else if (op is Code.Conv_I8 or Code.Conv_I or Code.Conv_U8)
            {
                var value = Pop();
                stack.Add(value is Number { Literal: true, Width: 4 } literal ? literal with { Width = 8 }
                    : new Unknown("a widened value"));
            }
            // A span local's address pushes the view it holds, as loading the local does.
            else if (op is null && InstructionOperands.AddressSlot(method, site, homes) is int addressed)
                stack.Add(slots[addressed].Components[0].Part == Part.Span
                    ? new LocalValue(addressed) : new LocalAddressValue(addressed));
            else if (body.Method.ObjectAt(state.Pc, Code.Initobj) is not null)
            {
                if (Pop() is not LocalAddressValue address) return Stop("zeroing storage other than a struct local");
                state.Moved = true;
                foreach (var field in slots[address.Slot].Components)
                    state.State[components.IndexOf(field)] = new Number("0", field.Width, Value: 0);
            }
            else if (body.Method.StructFieldAt(state.Pc) is { Opcode: Code.Ldfld, IsAggregate: false,
                Signed: false, Offset: var loadOffset })
            {
                var source = Pop();
                var slot = source switch
                {
                    LocalValue value => value.Slot, LocalAddressValue address => address.Slot, _ => -1
                };
                var field = slot < 0 ? null : slots[slot].Components.FirstOrDefault(component =>
                    component.Offset == loadOffset);
                if (field is null) return Stop("a field read outside a struct local");
                var held = (Value)state.State[components.IndexOf(field)];
                // A narrow field loads its low bytes zero-extended, as `narrowLoad` reads the word it holds.
                stack.Add(field.Width < 4 && held is Number { Literal: false } word
                    ? new Number(NarrowRead(word.Term, field.Width), 4) : held);
            }
            else if (body.Method.StructFieldAt(state.Pc) is { Opcode: Code.Stfld, IsAggregate: false,
                Offset: var storeOffset })
            {
                var value = Pop();
                var field = Pop() is LocalAddressValue address
                    ? slots[address.Slot].Components.FirstOrDefault(component =>
                    component.Offset == storeOffset) : null;
                if (field is null || value is not (Number or Unknown))
                    return Stop("a field store outside a struct local");
                state.Moved = true;
                state.State[components.IndexOf(field)] = value is Number { Literal: false } number && field.Width < 4
                    ? number with { Narrow = true } : value;
            }
            else if (op is null && Spans.MemberWidth(site, "get_Length", 0, extraction.Architecture) is not null)
            {
                if (Pop() is not LocalValue value || slots[value.Slot].Components[0].Part != Part.Span)
                    return Stop("the length of a span the outline does not follow");
                stack.Add(new SpanLengthValue(components.IndexOf(slots[value.Slot].Components[0])));
            }
            else if (op is null && Spans.MemberWidth(site, "Slice", 1, extraction.Architecture) is not null)
            {
                var count = Pop();
                var source = Pop();
                if (count is not Number { Term: "1" } || source is not LocalValue value ||
                    state.State[components.IndexOf(slots[value.Slot].Components[0])] is not SpanTerm { Tail: { } } span)
                    return Stop("a slice other than `Slice(1)` of a span known to be nonempty");
                var component = components.IndexOf(slots[value.Slot].Components[0]);
                PendingTail(state, component, span);
                stack.Add(new Sliced(component));
            }
            else if (op is null && Spans.MemberWidth(site, "get_Item", 1, extraction.Architecture) is not null)
            {
                var index = Pop();
                var source = Pop();
                if (index is not Number { Term: "0" } || source is not LocalValue value ||
                    state.State[components.IndexOf(slots[value.Slot].Components[0])] is not SpanTerm { Head: { } })
                    return Stop("an element other than the first of a span known to be nonempty");
                stack.Add(new Element(components.IndexOf(slots[value.Slot].Components[0])));
            }
            else if (stack.Count > 0 && stack[^1] is Element reading &&
                ReadsWidth(body.Method, state.Pc, site, extraction.Architecture, components[reading.Component].Width))
            {
                var element = (Element)Pop();
                var span = (SpanTerm)state.State[element.Component];
                if (state.Called) return Stop("a span read after a call");
                if (span.Written)
                    return Stop("a read of a span the loop writes, whose contents the frame does not carry");
                PendingHead(state, element.Component, span);
                stack.Add(new Number(span.Head!, components[element.Component].Width));
            }
            else if (op is Code.Ldlen)
            {
                if (Pop() is not WordArrayArgument array)
                    return Stop("the length of an array the outline does not follow");
                stack.Add(new ArrayLengthValue(array.Array));
            }
            // `ldlen` pushes the length as a 64-bit word, which a test of an `int` index narrows; a test reads
            // the narrowed word simplified.
            else if (op is Code.Conv_I4 && stack.Count > 0
                && stack[^1] is ArrayLengthValue length)
            {
                stack.RemoveAt(stack.Count - 1);
                var count = length.Array.Name + "Length";
                stack.Add(new Number($"(BitVec.ofNat 32 {count})", 4,
                    Stacked: $".scalar (.i32 ((BitVec.ofNat 64 {count}).setWidth 32))"));
            }
            else if (Arrays.Numeric(op, method, state.Pc) is { Store: false, Signed: false } arrayLoad &&
                stack.Count >= 2 && stack[^2] is WordArrayArgument read)
            {
                if (stack[^1] is not Number { Width: 4, Narrow: false } index || current is null ||
                    arrayLoad.Width != read.Array.Width)
                    return Stop("an array read the outline cannot name at an index and the element's width");
                if (read.Array.Writable)
                    return Stop("a read of the array the loop stores into, whose contents the frame does not carry");
                if (state.Moved || state.Called || !state.Obtained.Add(read.Array.Name + "Found"))
                    return Stop("an array read after a store, a call or another read of the iteration");
                stack.RemoveRange(stack.Count - 2, 2);
                stack.Add(new Number(ElementRead(read.Array, arrayLoad, index.Term, state.Facts),
                    read.Array.Width));
            }
            else if (Arrays.Numeric(op, method, state.Pc) is { Store: true } arrayStore &&
                stack.Count >= 3 && stack[^3] is WordArrayArgument stores)
            {
                var width = arrayStore.Width;
                if (stack[^2] is not Number { Width: 4, Narrow: false } index ||
                    stack[^1] is not Number { Narrow: false } stored || stored.Width != width || current is null)
                    return Stop("an array store the outline cannot name at an index and the element's width");
                if (state.Moved || state.Called)
                    return Stop("an array store after another store or a call of the iteration, whose memory the " +
                        "array's checks are not carried to");
                stack.RemoveRange(stack.Count - 3, 3);
                state.Facts.Add(ElementStore(stores.Array, arrayStore, index.Term, stored.Term));
                state.Moved = true;
            }
            else if (op == Code.Nop) { }
            else if (body.Method.BranchAt(state.Pc) is { } branch)
            {
                if (branch.Kind != ILOpCode.Br) return Event.Branch;
                state.Pc = branch.Target;
                return Event.Continue;
            }
            else if (body.Method.CallAt(state.Pc) is { Kind: not CallKind.Tail }) return Event.Call;
            else if (op is Code.Ret) return Event.Return;
            else if (scalarStore is { Width: 4 or 8 } spanWrite && stack.Count >= 2 &&
                stack[^2] is Element written && state.State[written.Component] is SpanTerm { Written: true })
            {
                var width = spanWrite.Width;
                if (state.Moved || state.Called)
                    return Stop("a span store after another store or a call of the iteration, whose memory the " +
                        "span's checks are not carried to");
                if (stack[^1] is not Number { Narrow: false } stored || stored.Width != width ||
                    components[written.Component].Width != width)
                    return Stop("a span store of a value the outline cannot name at the element's width");
                stack.RemoveRange(stack.Count - 2, 2);
                state.Facts.AddRange(SpanWrite(state, written.Component, stored.Term, spanWrite.Lemma));
                state.Moved = true;
            }
            else if (scalarStore is { Width: 4 or 8 } elementWrite && stack.Count >= 2 &&
                stack[^2] is AddedReference added && !state.Moved)
            {
                var width = elementWrite.Width;
                if (stack[^1] is not Number { Narrow: false } stored || stored.Width != width || added.Width != width)
                    return Stop("a store through `Unsafe.Add` of a value the outline cannot name at the " +
                        "element's width");
                stack.RemoveRange(stack.Count - 2, 2);
                state.Facts.AddRange(ElementWrite(added, stored.Term, elementWrite.Lemma));
                state.Moved = true;
            }
            else if (displacement is not null)
                return Stop("an `Unsafe.Add` other than one of a reference argument by a 32-bit index, written " +
                    "through before any other store of an iteration, which needs `add memory base width offset = " +
                    ".ok reference` (such as from `Writable.add_int`) and write authority in `footprint`");
            else if (body.Method.ArgumentAt(state.Pc) is int narrow)
            {
                var name = spec.Parameters[narrow].Name;
                return Stop($", a read of the narrow argument `{name}`, which the outline does not step",
                    showInstruction: true);
            }
            else return Stop(", which the outline does not step", showInstruction: true);
            state.Pc++;
            return Event.Continue;
        }

        // Span facts are destructured where a path first reads them, at the walk's current indent.
        Writer? current;
        string currentIndent = "";

        void PendingHead(PathState state, int component, SpanTerm span)
        {
            var name = components[component].Name;
            var apart = "";
            if (Writes && current is not null && state.Obtained.Add(name + "Apart"))
            {
                current.Wrapped($"{currentIndent}have {name}Apart :",
                    [$"∀ entry ∈ footprint {Arguments},", $"SpanApart {span.View} entry :="], "");
                current.Noted(currentIndent + "    ", "sorry", $"`{name}` lies apart from the memory the loop writes");
                apart = $" {name}Apart";
            }
            else if (Writes) apart = $" {name}Apart";
            Pending(state, $"obtain ⟨{name}Item, -, {name}Found, {name}Element⟩ :=",
                $"({span.Checked}.within wellFormed frame{apart}).head (by decide)");
        }


        /// <summary>Store `value` into the first element of the written span `component`, at the iteration's
        /// first memory; returns the facts the loop tactics step the store with.</summary>
        string[] SpanWrite(PathState state, int component, string value, string lemma)
        {
            var name = components[component].Name;
            var span = (SpanTerm)state.State[component];
            current!.Line($"{currentIndent}obtain ⟨{name}Item, {name}After, {name}Address, {name}Found, {name}Wrote,");
            current.Line($"{currentIndent}    {name}Frame⟩ :=");
            current.Line($"{currentIndent}  frame.write_span_head wellFormed {span.Checked} {value}");
            // The written memory is named so the loop tactics carry the span's checks to it.
            return [name + "Found", name + "Wrote", $"{lemma} {name}Wrote"];
        }

        /// <summary>Write `value` to the element `added` names, at the iteration's first memory, leaving its
        /// authority, index bound and footprint as holes; returns the facts the loop tactics step it with.</summary>
        string[] ElementWrite(AddedReference added, string value, string lemma)
        {
            var name = added.Base;
            var facts = new List<string>();
            ElementSlot(added, facts);
            var lean = current!;
            var indent = currentIndent;
            lean.Line($"{indent}obtain ⟨{name}After, {name}Wrote, -, -, -⟩ := {name}Slot.write_one {value}");
            // The frame at the written memory is what the loop tactics carry the iteration's other facts in.
            lean.Line($"{indent}have {name}Frame := frame.write {name}Wrote");
            lean.Line($"{indent}  (by simpa [numberBytes_length] using {name}Within)");
            lean.Line($"{indent}  (by simpa [Reference.element_allocation] using wellFormed.form_bound {name}Form)");
            return [name + "Add", $"{lemma} {name}Wrote"];
        }

        /// <summary>An index term as `toNat` and `element` read it: a name, or a word ascribed its type.</summary>
        static string IndexTerm(string term) => IndexName.IsMatch(term) ? term : $"({term} : W32)";

        /// <summary>Load element `index` of a read-only array at the iteration's first memory, its bound left to
        /// the author's definitions; adds the facts that step `ldelem` to `facts` and returns the loaded term.
        /// </summary>
        string ElementRead(Parameter array, Arrays.NumericAccess load, string index, List<string> facts)
        {
            var name = array.Name;
            var position = IndexTerm(index);
            var lean = current!;
            var indent = currentIndent;
            lean.Line($"{indent}have {name}Bound : {position}.toNat < {array.ElementsName}.length := by");
            ArrayObligation(lean, indent);
            var apart = "";
            if (Writes)
            {
                lean.Wrapped($"{indent}have {name}Apart :", [$"∀ entry ∈ footprint {Arguments},",
                    $"SpanApart (ArrayView.storage {Destructured(array)}) entry :="], "");
                if (sum is not null) lean.Line($"{indent}    by simp [footprint]");
                else lean.Noted(indent + "    ", "sorry", $"`{name}` lies apart from the memory the loop writes");
                apart = $" {name}Apart";
            }
            lean.Line($"{indent}obtain ⟨{name}Item, {name}Found, {name}Loaded⟩ :=");
            lean.Line($"{indent}  ({name}Checked.within wellFormed frame{apart}).contents.array_load");
            lean.Line($"{indent}    (frame.caller_array_valid wellFormed {name}Valid) (by decide) {name}Bound");
            lean.Line($"{indent}have {name}Step :=");
            lean.Wrapped($"{indent}  {load.LoadLemma}", $"(index := .i32 {index}) rfl {name}Found {name}Loaded".Terms(),
                "");
            // The step pushes the element through `numericOfWidth`, which these unfold to the element itself.
            facts.AddRange(new[] { name + "Step", "numericOfWidth", "BitVec.ofNat_toNat" }
                .Where(fact => !facts.Contains(fact)));
            return $"{array.ElementsName}[{position}.toNat]";
        }

        /// <summary>Store `value` into element `index` of the written array at the iteration's first memory,
        /// its bound, authority and footprint left to the author's definitions; returns the fact that steps
        /// `stelem`.</summary>
        string ElementStore(Parameter array, Arrays.NumericAccess store, string index, string value)
        {
            var name = array.Name;
            var width = array.Width;
            var position = IndexTerm(index);
            var element = $"{name}Base.element {width} {position}.toNat";
            var lean = current!;
            var indent = currentIndent;
            lean.Line($"{indent}have {name}Bound : {position}.toNat < {name}Length := by");
            ArrayObligation(lean, indent);
            lean.Line($"{indent}have {name}Slot : Writable current ({element}) {width} 0 1 := by");
            ArrayObligation(lean, indent);
            lean.Wrapped($"{indent}have {name}Within :",
                [$"∃ entry ∈ footprint {Arguments},", $"Within ({element}, {width}) entry := by"], "");
            ArrayObligation(lean, indent);
            lean.Line($"{indent}have {name}Element := arrayElement_of_access (width := {width})");
            lean.Line($"{indent}  (frame.caller_array_valid wellFormed {name}Valid) rfl rfl {name}Bound");
            lean.Line($"{indent}  (by simpa using {name}Slot 0 (by omega))");
            lean.Line($"{indent}obtain ⟨{name}After, {name}Wrote, -, -, -⟩ := {name}Slot.write_one {value}");
            // The frame at the written memory is what the loop tactics carry the iteration's other facts in.
            lean.Line($"{indent}have {name}Frame := frame.write {name}Wrote");
            lean.Line($"{indent}  (by simpa [numberBytes_length] using {name}Within)");
            lean.Line($"{indent}  (by simpa [Reference.element_allocation] using {name}Below)");
            lean.Line($"{indent}have {name}Step :=");
            lean.Wrapped($"{indent}  {store.StoreLemma}",
                $"(index := .i32 {index}) rfl {name}Element {name}Wrote".Terms(), "");
            return name + "Step";
        }

        /// <summary>Name the element `added` addresses with its write authority at the iteration's first memory,
        /// index bound, footprint entry and `add` fact; adds the facts a step through it needs to `facts`. With
        /// `caller`, authority and `add` are stated at the caller's memory, which the loop tactics carry past
        /// the iteration's local stores.</summary>
        string ElementSlot(AddedReference added, List<string> facts, bool caller = false)
        {
            var name = added.Base;
            var index = IndexTerm(added.Index);
            var element = $"{name}.element {added.Width} {index}.toNat";
            var lean = current!;
            var indent = currentIndent;
            // Each side condition follows from the author's definitions, so it is a hole only while they are.
            var closer = $"{indent}  cil_loop_obligation [invariant, Precondition, footprint]";
            var authority = caller ? name + "Reach" : name + "Slot";
            lean.Line($"{indent}have {authority} : Writable {(caller ? "initial" : "current")} ({element}) " +
                $"{added.Width} 0 1 := by");
            lean.Line(closer);
            lean.Line($"{indent}have {name}Small : {index}.toNat < 2 ^ 31 := by");
            lean.Line(closer);
            lean.Line($"{indent}have {name}Within : ∃ entry ∈ footprint {Arguments},");
            lean.Line($"{indent}    Within ({element}, {added.Width}) entry := by");
            lean.Line(closer);
            if (caller)
            {
                lean.Line($"{indent}have {name}Add := add_int_element wellFormed {name}Form {name}Small");
                lean.Line($"{indent}  (by simpa using {name}Reach 0 (by omega))");
                lean.Line($"{indent}have {name}Slot := {name}Reach.after_confined frame.confined wellFormed");
            }
            else
            {
                lean.Line($"{indent}have {name}Add := add_int_element frame.wellFormed");
                lean.Line($"{indent}  (frame.caller_form wellFormed {name}Form) {name}Small");
                lean.Line($"{indent}  (by simpa using {name}Slot 0 (by omega))");
            }
            facts.Add(name + "Add");
            return element;
        }

        void PendingTail(PathState state, int component, SpanTerm span)
        {
            var name = components[component].Name;
            Pending(state, $"obtain ⟨{name}Sliced, {name}Cut, {name}Next⟩ :=", $"{span.Checked}.tail");
        }

        void Pending(PathState state, string head, string fact)
        {
            if (current is null || !state.Obtained.Add(head)) return;
            current.Wrapped(currentIndent + head, [fact], "");
        }
    }

    static string LoopProof(Extraction extraction, Specification spec, Body body,
        IReadOnlyList<(int Head, int Latch)> loops, Names names, Writer lean) =>
        new LoopOutline(extraction, spec, body, loops, names).Emit(lean);
}
