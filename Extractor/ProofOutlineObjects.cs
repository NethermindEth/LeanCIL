using ILOpCode = System.Reflection.Metadata.ILOpCode;
using System.Text.RegularExpressions;
using Mono.Cecil;
using Mono.Cecil.Cil;

namespace Nethermind.LeanCIL;

// Class instances in an outline: the named fields an extraction emits, the premises and footprint they give an
// object argument, and the straight-line walk that steps field loads, stores, calls and numeric locals.
internal static partial class ProofOutline
{
    /// <summary>A field an extraction names by the Lean term `Lean`: a word of `Width` bytes, an object reference,
    /// or the origin of a whole array of `Element`, a Lean `ArrayElement` term.</summary>
    /// <remarks>`Stem` names the field inside longer names, such as its facts, so it is always a plain identifier:
    /// the field's name, or `Field` and its offset, which starts no other field's name, when the field's name is not
    /// plain or a longer name would be one the outline already uses.</remarks>
    sealed record ViewField(string Lean, string Stem, ClassViews.FieldKind Kind, int? Width, Arrays.Element? Element,
        int Offset, bool Stored, int[] Loaders, int[] Storers);

    /// <summary>The fields an extraction's `Extracted.Classes` names, by the type of their class, and whether
    /// any of its methods stores each.</summary>
    sealed class FieldViews
    {
        readonly Dictionary<string, ViewField[]> classes = new(StringComparer.Ordinal);
        readonly IReadOnlyDictionary<(int Method, int Pc), ClassViews.FieldOperation> fieldSites;

        internal FieldViews(Extraction extraction)
        {
            fieldSites = extraction.ClassFields;
            string[] plain = [.. extraction.Views.SelectMany(view => view.Fields).Select(field => field.Name)
                .Where(IdentityText.IsPlain).Select(Capitalized)];
            foreach (var view in extraction.Views)
                classes[view.Type] = [.. view.Fields.Select(field =>
                {
                    var lean = $"{view.Path}.{field.Lean}";
                    var stem = IdentityText.IsPlain(field.Name) && extraction.Naming.Allows(lean)
                        ? extraction.Naming.Give(field.Name, lean) : OffsetStem(field.Offset, plain);
                    return new ViewField(lean, stem, field.Kind, field.Width, field.Element, field.Offset,
                        field.Storers.Length > 0, field.Loaders, field.Storers);
                })];
        }

        // Fact names continue a stem with digits or words. An object's fields differ in offset, also from its bases',
        // and `_` ends the offset's digits, so only a `plain` name can start like this one.
        static string OffsetStem(int offset, string[] plain)
        {
            var stem = $"Field{offset}_";
            while (plain.Any(name => name.StartsWith(stem, StringComparison.Ordinal))) stem += "_";
            return stem;
        }

        /// <summary>The reachable field load or store used to generate the named class view at this site.</summary>
        internal ClassViews.FieldOperation? FieldAt(int method, int pc) => fieldSites.GetValueOrDefault((method, pc));

        /// <summary>The short name of an array element some named field holds arrays of, or none.</summary>
        internal string? ElementType(Arrays.Element element) => classes.Values.SelectMany(fields => fields)
            .FirstOrDefault(field => field.Kind == ClassViews.FieldKind.Array && field.Element == element) is { } named
            ? named.Lean + ".elementType" : null;

        /// <summary>The named fields of an instance of `type`: its class's and its bases', nearest first.</summary>
        internal ViewField[] Of(TypeReference type) =>
            [.. new[] { type }.Concat(ObjectTypes.Bases(type))
                .SelectMany(owner => classes.GetValueOrDefault(GenericEvidence.ObjectType(owner)) ?? [])];
    }

    /// <summary>The premise an object argument gives each named field: `Owned` when some method stores it.</summary>
    static string FieldPremise(ViewField field, string memory, string name) =>
        $"{field.Lean}.{(field.Stored ? "Owned" : "Readable")} {memory} {name}";

    /// <summary>The fact naming an object argument's field.</summary>
    static string FieldFact(Parameter parameter, ViewField field) =>
        parameter.Name + Capitalized(field.Stem);

    /// <summary>The objects and arrays a straight-line body reaches, the facts its statement assumes of each, the
    /// binders of those fields hold, and the footprint it writes, as the walk of the body finds them.</summary>
    sealed class ObjectPlan
    {
        internal List<(string Name, string Statement)> Premises { get; } = [];
        internal List<(string Name, string Type)> Targets { get; } = [];
        internal List<string> Entries { get; } = [];
    }

    /// <summary>An object a body reaches: an argument, or the object a reference field of one holds, which the
    /// statement binds as a target.</summary>
    sealed record Reached(string Name, ViewField[] Fields, string? Held = null, string? Holder = null);

    /// <summary>A whole array of values a body reaches, `Name` of `Length` elements of `Element` with the fact
    /// `Whole`: an argument, or the array `Field` of `Holder` holds before any write, which the statement binds
    /// as a target with the fact `Held`.</summary>
    sealed record HeldArray(string Name, string Length, string Element, string Whole, string? Held = null,
        Reached? Holder = null, ViewField? Field = null, Parameter? Words = null)
    {
        /// <summary>The array as a stack value.</summary>
        internal string View => Words?.Name ?? $"⟨.address {Name}, {Length}, {Element}⟩";
    }

    /// <summary>A use of an array of values after `Stores` writes that checks it is a whole live array: an
    /// argument load, a length, a store or a return.</summary>
    sealed record ArrayUse(HeldArray Array, int Stores, bool Length = false);

    /// <summary>A numeric local access, with its frozen value and execution-memory revision.</summary>
    sealed record LocalAccess(int Index, string Value, int Width, int Stores, bool Store);

    /// <summary>Entry into a numeric frame; its homes lie above the caller's watermark.</summary>
    sealed record ObjectFrameEntry;

    /// <summary>Detects numeric byte homes, including kinds the outline must explicitly reject.</summary>
    static bool HasNumericObjectHomes(MethodDefinition method) => method.Body.Variables.Any(variable =>
        LeanEmitter.Narrow(variable.VariableType) is not null ||
        EnumTypes.Storage(variable.VariableType).FullName is "System.Int32" or "System.UInt32" or
            "System.Int64" or "System.UInt64" or "System.IntPtr" or "System.UIntPtr");

    /// <summary>A scalar element read and the field footprints its contents must be disjoint from.</summary>
    sealed record WordRead(Parameter Array, string Index, int Stores, string Name,
        (Access Write, string Apart)[] Writes, bool CallerIndex, Arrays.NumericAccess Load);

    enum AccessKind { Load, Store, Read, Own }

    /// <summary>A field access in program order, after `Stores` earlier writes; `Read` and `Own` are the facts
    /// a call's contract needs of the caller's object.</summary>
    /// <remarks>A reference store of a value that is not an object the body reaches names it by `Value` and the
    /// fact that it forms by `Formed`. An array field access loads or stores `Array`. `Called` means only a
    /// callee's footprint, rather than a concrete store equation, describes the memory change.</remarks>
    sealed record Access(Reached Object, ViewField Field, AccessKind Kind, bool Signed, int Stores,
        string? Value = null, Reached? Target = null, string? Formed = null, HeldArray? Array = null,
        bool Called = false)
    {
        /// <summary>A load of a reference field whose class is outside the model: its value is named, never
        /// read through.</summary>
        internal bool Opaque => Kind == AccessKind.Load && Field.Kind == ClassViews.FieldKind.Reference &&
            Target is null;
    }

    /// <summary>A `newarr` of `Length` elements of the class `Scope` and `Name` spell, the first write of the body,
    /// which binds the fresh array as `Array`.</summary>
    sealed record Allocation(string Array, string Scope, string Name, int Length, int Stores)
    {
        internal string Element => Array + "Element";
    }

    enum ElementKind { Length, Load, Store }

    /// <summary>An access of an array argument after `Stores` earlier writes: its length, or a load or store of the
    /// element at `Index`, a `Nat` term, whose fact is `Slot`. A store writes and a load pushes `Value`: an object
    /// the body reaches as `Target`, null, or a reference outside the model whose formation in the caller's memory
    /// `Formed` states. A `Reread` load reads back what an earlier store on its path wrote.</summary>
    sealed record ElementAccess(string Array, ElementKind Kind, int Stores, string? Index = null,
        string? Value = null, Reached? Target = null, string? Formed = null, string? Slot = null, bool Reread = false,
        bool LiteralIndex = false)
    {
        /// <summary>The premise that the stored object passes the covariance check of the array's element class.
        /// </summary>
        internal string? Storable => Kind == ElementKind.Store && Value != ".null" ? Slot + "Storable" : null;
    }

    /// <summary>A call through a callee's contract: the facts its precondition needs, the field it writes as a
    /// store of the caller's object, if any, and for each object the callee loads from a reference field, the
    /// caller's object that field holds and the fact that says so.</summary>
    /// <remarks>A call through an `Open` contract also records each of the callee's objects with the caller's
    /// object `Passed` for it, the contract's `Input` at the call and `Where` the call is.</remarks>
    sealed record CallStep(Callee Callee, int Stores, int FieldMemory, Access[] Needs, Reached[] Live,
        Access? Writes, int Number,
        FieldTarget[] Found, (Reached Callee, Reached Passed)[] Passed) : IContractCall
    {
        public required int Executed { get; init; }
        string IContractCall.Contract => Callee.Name;
        string IContractCall.Result => Callee.Spec.Result?.Lean ?? "Unit";
        bool IContractCall.OnlyWords => Passed.Length == 0;
        internal string? Input { get; init; }
        internal string? Where { get; init; }
        public Reached[] Waiting { get; init; } = [];
    }

    /// <summary>The object `Target` that `Holder`'s reference `Field` holds at a call and the fact `Held` that
    /// says so: a premise of the caller's memory, or with `Written` the `held` fact of the store at that write.
    /// </summary>
    sealed record FieldTarget(Reached Target, string Held, Reached Holder, ViewField Field, int Written = 0);

    /// <summary>A static helper over words whose contract the author states: the outline names its inputs, steps
    /// its body against the contract and leaves `pre` and `post` as holes.</summary>
    sealed record Stub(int Index, string Name, MethodDefinition Method, string[] Inputs, int[] Widths, int Result);

    /// <summary>A call through a stub's contract after `Stores` writes, which stores nothing and only enters its
    /// activation: `Input` is the contract's input at the call and `Number` names its result and postcondition.
    /// </summary>
    sealed record StubCall(Stub Stub, string Input, int Stores, int Number, string Where, int Executed)
        : IContractCall
    {
        public Reached[] Waiting { get; init; } = [];
        string IContractCall.Contract => Stub.Name;
        string IContractCall.Result => WordType(Stub.Result);
        bool IContractCall.OnlyWords => true;
    }

    /// <summary>A call composed through a contract, whose final memory and output of type `Result` are named after
    /// `Stores` and `Number`.</summary>
    interface IContractCall
    {
        string Contract { get; }
        string Result { get; }
        bool OnlyWords { get; }
        int Stores { get; }
        int Number { get; }
        /// <summary>How many instructions of the path have run once the call returns.</summary>
        int Executed { get; }
        /// <summary>The objects on the stack below the call's arguments.</summary>
        Reached[] Waiting { get; }
    }

    /// <summary>The end of a callee's path that throws at `Where`; its contract's `pre` must exclude the path.
    /// </summary>
    sealed record Thrown(string Where);

    /// <summary>A test of named words that splits the body: `Fact` names `Condition` on the side that holds it
    /// and its negation on the other, and each side is walked from where it continues to its own return.</summary>
    sealed record Split(string Fact, string Condition, (string Where, ObjectWalk Walk) Holds,
        (string Where, ObjectWalk Walk) Fails);

    /// <summary>A callee the outline states a contract for from its own walk: the facts it needs of its
    /// objects, at most one field it writes, and its result in terms of its arguments, the objects it loads
    /// from reference fields and its initial memory.</summary>
    /// <remarks>An `Open` callee tests what it reads, so each side returns its own word: its contract asks the
    /// facts its body needs and leaves the rest of `pre` and `post` to the author. A conditional
    /// effect records which side calls or stores.</remarks>
    sealed record Callee(int Index, string Name, Specification Spec, ObjectWalk Walk, ObjectPlan Plan,
        bool Open = false, BranchEffect? Effect = null)
    {
        internal Access? Store => Effect?.Write ??
            Walk.Steps.OfType<Access>().SingleOrDefault(access => access.Kind == AccessKind.Store);

        internal Reached[] Targets => [.. Walk.Objects.Where(reached => reached.Holder is not null)];
    }

    /// <summary>One returning side writes a word or calls a pure leaf. The other only enters the helper.</summary>
    sealed record BranchEffect(Split Test, bool WhenTrue, string Evidence, Access? Write = null)
    {
        internal static BranchEffect? From(Split test)
        {
            if (test.Holds.Walk.Returned is null || test.Fails.Walk.Returned is null) return null;
            var holds = test.Holds.Walk.Steps;
            var fails = test.Fails.Walk.Steps;
            if (holds.Count + fails.Count != 1) return null;
            var whenTrue = holds.Count == 1;
            return (whenTrue ? holds[0] : fails[0]) switch
            {
                CallStep call => new(test, whenTrue, $"post{call.Number}"),
                Access { Kind: AccessKind.Store, Field.Kind: ClassViews.FieldKind.Word, Value: not null } store =>
                    new(test, whenTrue, $"held{store.Stores + 1}", store),
                _ => null
            };
        }

        internal string Post
        {
            get
            {
                const string unchanged = "final = initial.enterActivation";
                var changed = Write is null ? "final = initial.enterActivation.enterActivation"
                    : $"{Write.Field.Lean}.Holds final {Write.Object.Name} {Write.Value}";
                var (holds, fails) = WhenTrue ? (changed, unchanged) : (unchanged, changed);
                return $"(if {Test.Condition} then {holds} else {fails}) ∧ sorry";
            }
        }
    }

    /// <summary>A body without loops as the facts that step it: field loads and stores of the objects it reaches,
    /// calls through their callees' contracts, locals, null tests of objects and splits on tests of named words,
    /// and references to classes outside the model that it loads, compares, tests and stores but never reads
    /// through; null with the reason when it does more.</summary>
    /// <remarks>A `linear` walk reads every op once in order, ignoring where branches go, to find which fields of
    /// which objects a body with loops touches; its steps are not a proof.</remarks>
    /// <remarks>With `throws`, for a callee, a path may end in a throw, which its contract's `pre` must exclude.
    /// </remarks>
    sealed class ObjectWalk(Specification spec, Method emitted, FieldViews views, Func<int, Callee?> callees,
        IReadOnlyDictionary<int, int> homes, bool linear = false, bool numericHomes = false,
        Func<int, Stub?>? stubs = null, bool throws = false,
        int methodIndex = 0)
    {
        internal string? Stopped { get; private set; }
        internal string? Returned { get; private set; }

        /// <summary>The constant the returned word spells, when the body returns one.</summary>
        Word? returnedWord;
        internal List<Reached> Objects { get; private init; } = [];
        internal List<object> Steps { get; } = [];
        internal bool NumericHomes => numericHomes;

        abstract record Item;
        /// <summary>A named word. Bare numerals and negative literals retain their value for branch and array proofs.</summary>
        sealed record Word(string? Term, int Width, long Literal = 0, bool Numeral = false) : Item;
        sealed record Instance(Reached Object) : Item;
        sealed record Null : Item;
        /// <summary>A reference to an object outside the model, as the field it was loaded from names it before any
        /// write in a parenthesized `Term`, with the fact that it forms then.</summary>
        sealed record Opaque(string Term, string Formed) : Item;
        /// <summary>An array of class references: an argument, or one the body allocates.</summary>
        sealed record ArrayArgument(string Name) : Item;
        /// <summary>A whole array of values: an argument, or one a field holds.</summary>
        sealed record Values(HeldArray Array) : Item;

        /// <summary>The arrays of values the body reaches, shared by every path.</summary>
        internal List<HeldArray> Arrays { get; private init; } = [];

        /// <summary>The fact naming each element of an array the body loads or stores, by array and index, shared
        /// by every path.</summary>
        Dictionary<(string Array, string Index), string> Slots { get; init; } = [];

        /// <summary>The array the body allocates, if any.</summary>
        internal Allocation? Fresh { get; private set; }

        /// <summary>The value stored into each element fact, shared by every path.</summary>
        Dictionary<string, string> Stored { get; init; } = [];

        /// <summary>Separation premises shared by all paths and reads of the same array and field.</summary>
        Dictionary<(Parameter Array, Reached Object, ViewField Field), string> ArrayApart { get; init; } = [];

        int stores;
        int fieldMemory;
        int calls;
        int splits;
        // Instructions run on the path so far, with the current one.
        int executed;
        object[] previous = [];

        /// <summary>The steps on this path, from the start of the body.</summary>
        IEnumerable<object> PathSteps => previous.Concat(Steps);

        /// <summary>The numbers of the stub calls on this path, whose postconditions its return may use.</summary>
        internal IEnumerable<int> Stubbed => PathSteps.Select(step => step switch
        {
            StubCall call => call.Number,
            CallStep { Callee.Open: true } call => call.Number,
            _ => (int?)null
        }).OfType<int>();

        /// <summary>The steps on every path through the body, each side of a split after the steps before it.
        /// </summary>
        internal IEnumerable<object> Flattened => Flatten(Steps);

        internal static IEnumerable<object> Flatten(IEnumerable<object> steps) => steps.SelectMany(step =>
            step is Split split ? split.Holds.Walk.Flattened.Concat(split.Fails.Walk.Flattened) : new[] { step });

        internal IEnumerable<Access> Accesses => Flattened.SelectMany(step => step switch
        {
            Access access => [access],
            CallStep call => call.Needs,
            _ => Enumerable.Empty<Access>()
        });

        internal bool Run(Func<int, string> location)
        {
            if (numericHomes && spec.Method.Body.Variables.Count > 0)
            {
                if (!spec.Method.Body.InitLocals)
                {
                    Stopped = "numeric local homes without supported initial values";
                    return false;
                }
                if (spec.Method.Body.Variables.Any(variable =>
                    EnumTypes.Storage(variable.VariableType).FullName is not
                        ("System.Int32" or "System.UInt32" or "System.Int64" or "System.UInt64")))
                {
                    Stopped = "a class frame with mixed numeric homes and unsupported local kinds";
                    return false;
                }
            }
            foreach (var parameter in spec.Objects) Objects.Add(new Reached(parameter.Name, parameter.Fields));
            foreach (var parameter in spec.ValueArrays)
                Arrays.Add(new HeldArray(parameter.Name, parameter.LengthName, parameter.ArrayElement,
                    parameter.WholeName));
            foreach (var parameter in spec.Parameters.Where(parameter => parameter.Shape == ParameterShape.WordArray))
                Arrays.Add(new HeldArray(parameter.Name + "Origin", parameter.Name + ".length", parameter.ArrayElement,
                    parameter.WholeName, Words: parameter));
            if (numericHomes)
            {
                Steps.Add(new ObjectFrameEntry());
                stores = 1;
            }
            if (!Walk(0, [], new(), [], location)) return false;
            if (numericHomes && (Accesses.Any(access => access.Field.Kind != ClassViews.FieldKind.Word) ||
                Flattened.Any(step => step is Allocation or ElementAccess || step is ArrayUse { Array.Words: null })))
            {
                Stopped = "a numeric class frame with reference-field or reference-array effects";
                return false;
            }
            return true;
        }

        /// <summary>Walks from `start` with the stack, locals and visited pcs of the path that reaches it.</summary>
        bool Walk(int start, List<Item> stack, Dictionary<int, Item> locals, HashSet<int> visited,
            Func<int, string> location)
        {
            for (var pc = start; pc < emitted.InstructionCount; pc++)
            {
                var op = emitted.StackCodeAt(pc);
                var classField = views.FieldAt(methodIndex, pc);
                Item? Pop()
                {
                    if (stack.Count == 0) return null;
                    var top = stack[^1];
                    stack.RemoveAt(stack.Count - 1);
                    return top;
                }
                bool Stop(string reason, bool showInstruction = false)
                {
                    Stopped = StopAt(spec.Method, pc, reason, showInstruction);
                    return false;
                }
                Reached[] Waiting() => [.. stack.OfType<Instance>().Select(instance => instance.Object).Distinct()];
                // Walks each side of a test from where it continues, with what the path holds so far.
                bool Branch(string condition, bool takenWhenTrue, int target)
                {
                    var (holds, fails) = takenWhenTrue ? (target, pc + 1) : (pc + 1, target);
                    var walks = new[] { holds, fails }.Select(next => (Next: next, Walk: new ObjectWalk(spec, emitted,
                        views, callees, homes, linear, numericHomes, stubs, throws, methodIndex)
                    { Objects = Objects, Arrays = Arrays,
                        Slots = Slots, Stored = Stored, ArrayApart = ArrayApart,
                        stores = stores, fieldMemory = fieldMemory,
                        calls = calls, splits = splits + 1, Fresh = Fresh, previous = [.. PathSteps] })).ToArray();
                    Steps.Add(new Split($"branch{splits + 1}", condition, (location(holds), walks[0].Walk),
                        (location(fails), walks[1].Walk)));
                    foreach (var side in walks)
                        if (!side.Walk.Walk(side.Next, [.. stack], new(locals), [.. visited], location))
                        {
                            Stopped = side.Walk.Stopped;
                            return false;
                        }
                    return true;
                }
                if (!visited.Add(pc)) return Stop("a backward jump");
                executed = visited.Count;
                var branchSite = emitted.BranchAt(pc);
                if (emitted.ArgumentAt(pc) is int argument && MethodArguments.Plain(spec.Method, argument))
                {
                    var parameter = spec.Parameters[argument];
                    Item? item = parameter.Shape switch
                    {
                        ParameterShape.Object => new Instance(Objects.First(reached => reached.Name == parameter.Name)),
                        ParameterShape.Scalar => new Word(parameter.Name, parameter.Width),
                        ParameterShape.Array => new ArrayArgument(parameter.Name),
                        ParameterShape.ValueArray => new Values(Arrays.First(array => array.Name == parameter.Name)),
                        ParameterShape.WordArray => new Values(Arrays.First(array => array.Words == parameter)),
                        _ => null
                    };
                    if (item is null) return Stop($"the argument `{parameter.Name}`, which needs a case split");
                    // The argument is checked again in the memory it is loaded in.
                    if (item is Values loaded) Steps.Add(new ArrayUse(loaded.Array, stores));
                    stack.Add(item);
                }
                else if (op is null && InstructionOperands.StoreSlot(spec.Method,
                    spec.Method.Body.Instructions[pc], homes) is int storedSlot)
                {
                    if (Pop() is not { } item) return Stop("a local store of an empty stack");
                    // An array home checks the view it takes and the view it gives back.
                    if (item is Values stored) Steps.Add(new ArrayUse(stored.Array, stores));
                    if (numericHomes)
                    {
                        if (item is not Word { Term: { } value } word)
                            return Stop("a numeric local store whose value the outline cannot name");
                        Steps.Add(new LocalAccess(storedSlot, value, word.Width, stores++, true));
                    }
                    locals[storedSlot] = item;
                }
                else if (op is null && InstructionOperands.LoadSlot(spec.Method,
                    spec.Method.Body.Instructions[pc], homes) is int loadedSlot)
                {
                    if (!locals.TryGetValue(loadedSlot, out var item))
                        return Stop("a local the body reads before it stores it");
                    if (item is Values loaded) Steps.Add(new ArrayUse(loaded.Array, stores));
                    if (numericHomes && item is Word { Term: { } value } word)
                        Steps.Add(new LocalAccess(loadedSlot, value, word.Width, stores, false));
                    stack.Add(item);
                }
                else if (op is Code.Ldnull) stack.Add(new Null());
                else if (op is Code.Dup)
                {
                    if (stack.Count == 0) return Stop("a duplicate of an empty stack");
                    stack.Add(stack[^1]);
                }
                else if (op is Code.Pop)
                {
                    if (Pop() is null) return Stop("a pop of an empty stack");
                }
                else if (linear && branchSite is { } jump)
                {
                    for (var operand = 0; operand < Body.BranchOperands(jump.Kind); operand++)
                        if (Pop() is null) return Stop(" on an empty stack", showInstruction: true);
                }
                else if (branchSite is { Kind: ILOpCode.Brfalse or ILOpCode.Brtrue } nullTest &&
                    stack.Count > 0 && stack[^1] is Opaque)
                {
                    var tested = (Opaque)Pop()!;
                    if (stores > 0) return Stop(Unformed(tested));
                    // `brfalse` takes its target when the reference is null.
                    return Branch($"{tested.Term[1..^1]} = .null", nullTest.Kind == ILOpCode.Brfalse, nullTest.Target);
                }
                else if (branchSite is { Kind: ILOpCode.Beq or ILOpCode.Bne_un } equalityTest && stack.Count > 1 &&
                    (stack[^1] is Opaque || stack[^2] is Opaque))
                {
                    var right = Pop();
                    var left = Pop();
                    if (Compared(left, right) is not { } condition) return Stop(Uncompared, showInstruction: true);
                    return Branch(condition, equalityTest.Kind == ILOpCode.Beq, equalityTest.Target);
                }
                else if (op is Code.Ceq or Code.Cgt_Un
                    && stack.Count > 1 &&
                    (stack[^1] is Opaque || stack[^2] is Opaque))
                {
                    var right = Pop();
                    var left = Pop();
                    // `cgt.un` on references is defined only against null.
                    if (Compared(left, right) is null || op == Code.Cgt_Un && right is not Null)
                        return Stop(Uncompared, showInstruction: true);
                    stack.Add(new Word(null, 4));
                }
                else if (branchSite is { Kind: ILOpCode.Brfalse or ILOpCode.Brtrue } objectTest &&
                    stack.Count > 0 && stack[^1] is not Word)
                {
                    // An argument object is never null, so its test always goes one way.
                    var zero = Pop() is Null;
                    if (zero == (objectTest.Kind == ILOpCode.Brfalse)) pc = objectTest.Target - 1;
                }
                else if (branchSite is { Kind: not ILOpCode.Br } test)
                {
                    var operands = new Word?[Body.BranchOperands(test.Kind)];
                    for (var position = operands.Length - 1; position >= 0; position--)
                        operands[position] = Pop() as Word;
                    if (operands.Any(operand => operand?.Term is null) ||
                        operands.Any(operand => operand!.Width != operands[0]!.Width))
                        return Stop(" on a value the outline does not name", showInstruction: true);
                    var terms = operands.Select(operand => new Body.Operand(operand!.Term!,
                        operand.Numeral ? operand.Literal : null)).ToArray();
                    var (condition, takenWhenTrue) = Body.Test(test.Kind, terms, 8 * operands[0]!.Width);
                    return Branch(condition, takenWhenTrue, test.Target);
                }
                else if (branchSite is { Kind: ILOpCode.Br } branch) pc = branch.Target - 1;
                else if (emitted.ConstantAt(pc) is { Width: 32 or 64 } constant)
                    stack.Add(new Word(constant.Numeral ? $"{constant.Value}" : $"({constant.Value})",
                        constant.Width == 64 ? 8 : 4, constant.Value, constant.Numeral));
                else if (ArithmeticSymbol(op) is { } symbol)
                {
                    if (Pop() is not Word right || Pop() is not Word left || left.Width != right.Width)
                        return Stop("arithmetic on a value the outline cannot name");
                    stack.Add(new Word(left.Term is null || right.Term is null ? null
                        : $"({left.Term} {symbol} {right.Term})", left.Width));
                }
                else if (op is Code.Conv_U8 or Code.Conv_I8 or Code.Conv_I)
                {
                    if (Pop() is not Word { Width: 4 } word)
                        return Stop("a widening of a value the outline cannot name");
                    var widen = op == Code.Conv_U8 ? "setWidth" : "signExtend";
                    // A constant has no width of its own, and Lean reads `0.` as the start of a decimal.
                    var narrow = word.Numeral || word.Literal != 0 ? $"({word.Term} : W32)" : word.Term;
                    stack.Add(new Word(word.Term is null ? null : $"({narrow}.{widen} 64)", 8));
                }
                // Values the steps compute but the outline does not name: they may be returned, not stored.
                else if (op is Code.Shl or Code.Shr or Code.Shr_Un
                    or Code.Ceq or Code.Cgt or
                    Code.Cgt_Un or Code.Clt or Code.Clt_Un)
                {
                    if (Pop() is not Word || Pop() is not Word left)
                        return Stop(" on a value that is not a word", showInstruction: true);
                    stack.Add(new Word(null, op is Code.Ceq or Code.Cgt or Code.Cgt_Un
                        or Code.Clt or Code.Clt_Un
                        ? 4 : left.Width));
                }
                else if (op is Code.Neg or Code.Conv_I1 or Code.Conv_I2
                    or Code.Conv_I4 or
                    Code.Conv_U1 or Code.Conv_U2 or Code.Conv_U4)
                {
                    if (Pop() is not Word word) return Stop(" on a value that is not a word", showInstruction: true);
                    stack.Add(new Word(null, op == Code.Neg ? word.Width : 4));
                }
                else if (classField is { Store: false, Kind: ClassViews.FieldKind.Word } load)
                {
                    if (Pop() is not Instance instance || Field(instance, load) is not { } field)
                        return Stop("a field load of an object the outline cannot name");
                    var signed = load.Signed;
                    Steps.Add(new Access(instance.Object, field, AccessKind.Load, signed, stores));
                    var term = $"({field.Lean}.of {Memory(fieldMemory)} " +
                        $"{instance.Object.Name})";
                    stack.Add(field.Width switch
                    {
                        < 4 => new Word($"({term}.{(signed ? "signExtend" : "setWidth")} 32)", 4),
                        _ => new Word(term, field.Width!.Value)
                    });
                }
                else if (classField is { Store: true, Kind: ClassViews.FieldKind.Word } store)
                {
                    var value = Pop();
                    if (Pop() is not Instance instance || Field(instance, store) is not { } field)
                        return Stop("a field store into an object the outline cannot name");
                    if (value is not Word word || word.Width != field.Width)
                        return Stop($"a store into `{field.Lean}` of a value of another width, which the field " +
                            "truncates");
                    if (word.Term is null && !linear)
                        return Stop($"a store into `{field.Lean}` of a value the outline does not name");
                    if (instance.Object.Holder is not null)
                        return Stop($"a store into `{field.Lean}` of an object a field holds, which the footprint " +
                            "cannot name");
                    Steps.Add(new Access(instance.Object, field, AccessKind.Store, false, stores++, word.Term));
                    fieldMemory = stores;
                }
                else if (classField is { Store: false, Kind: ClassViews.FieldKind.Reference } referenceLoad)
                {
                    if (Pop() is not Instance instance || Field(instance, referenceLoad) is not { } field)
                        return Stop("a reference field load of an object the outline cannot name");
                    var held = spec.Method.Body.Instructions[pc].Operand is FieldReference { FieldType: var type }
                        ? type : null;
                    if (held is not null && ObjectTypes.Opaque(held))
                    {
                        if (stores > 0)
                            return Stop($"a load of `{field.Lean}` after a store, whose reference the statement " +
                                "forms only in the caller's memory");
                        Steps.Add(new Access(instance.Object, field, AccessKind.Load, false, stores));
                        stack.Add(new Opaque($"({field.Lean}.of initial {instance.Object.Name})",
                            Fact(instance.Object, field) + "Forms.formed"));
                        continue;
                    }
                    if (stores > 0)
                        return Stop($"a load of `{field.Lean}` after a store, whose target the statement names " +
                            "in the caller's memory");
                    // Loads of one field on any path reach one target, since no store comes before them.
                    var name = instance.Object.Name + Capitalized(field.Stem);
                    var reached = Objects.FirstOrDefault(other => other.Name == name + "Target");
                    if (reached is null)
                    {
                        if (held is null || !ObjectTypes.Is(held))
                            return Stop($"a load of `{field.Lean}`, whose class the outline cannot name");
                        reached = new Reached(name + "Target", views.Of(held), name + "Held", instance.Object.Name);
                        Objects.Add(reached);
                    }
                    Steps.Add(new Access(instance.Object, field, AccessKind.Load, false, stores, Target: reached));
                    stack.Add(new Instance(reached));
                }
                else if (classField is { Store: true, Kind: ClassViews.FieldKind.Reference } referenceStore)
                {
                    var value = Pop();
                    if (Pop() is not Instance instance || Field(instance, referenceStore) is not { } field)
                        return Stop("a reference field store into an object the outline cannot name");
                    if (instance.Object.Holder is not null)
                        return Stop($"a store into `{field.Lean}` of an object a field holds, which the footprint " +
                            "cannot name");
                    if (value is Opaque { } late && CallWrote) return Stop(Uncarried(late));
                    Access? stored = value switch
                    {
                        Instance target => new(instance.Object, field, AccessKind.Store, false, stores,
                            Target: target.Object),
                        Null => new(instance.Object, field, AccessKind.Store, false, stores, ".null", Formed: "rfl"),
                        Opaque opaque => new(instance.Object, field, AccessKind.Store, false, stores, opaque.Term,
                            Formed: opaque.Formed),
                        _ => null
                    };
                    if (stored is null)
                        return Stop($"a store into `{field.Lean}` of a value the outline cannot name");
                    Steps.Add(stored);
                    fieldMemory = ++stores;
                }
                else if (classField is { Store: false, Kind: ClassViews.FieldKind.Array } arrayLoad)
                {
                    if (Pop() is not Instance instance || Field(instance, arrayLoad) is not { } field)
                        return Stop("an array field load of an object the outline cannot name");
                    if (stores > 0)
                        return Stop($"a load of `{field.Lean}` after a store, whose array the statement names " +
                            "in the caller's memory");
                    // Loads of one field on any path reach one array, since no store comes before them.
                    var name = instance.Object.Name + Capitalized(field.Stem);
                    var held = Arrays.FirstOrDefault(array => array.Name == name + "Array");
                    if (held is null)
                        Arrays.Add(held = new HeldArray(name + "Array", name + "Length", field.Lean + ".elementType",
                            name + "Whole", name + "Held", instance.Object, field));
                    Steps.Add(new Access(instance.Object, field, AccessKind.Load, false, stores, Array: held));
                    stack.Add(new Values(held));
                }
                else if (classField is { Store: true, Kind: ClassViews.FieldKind.Array } arrayStore)
                {
                    var value = Pop();
                    if (Pop() is not Instance instance || Field(instance, arrayStore) is not { } field)
                        return Stop("an array field store into an object the outline cannot name");
                    if (instance.Object.Holder is not null)
                        return Stop($"a store into `{field.Lean}` of an object a field holds, which the footprint " +
                            "cannot name");
                    // A null array reaches the store only as the view an array local holds, which no item names.
                    if (value is Null)
                        return Stop($"a store of null into `{field.Lean}`, whose null view the outline does not name");
                    if (value is not Values values)
                        return Stop($"a store into `{field.Lean}` of an array the outline cannot name");
                    Steps.Add(new ArrayUse(values.Array, stores));
                    Steps.Add(new Access(instance.Object, field, AccessKind.Store, false, stores++,
                        $"(.address {values.Array.Name})", Array: values.Array));
                    fieldMemory = stores;
                }
                else if (LeanCIL.Arrays.Numeric(op, spec.Method, pc, methodIndex) is
                    { Store: false, Width: 4 or 8, Signed: false } elementLoad)
                {
                    var index = Pop();
                    if (Pop() is not Values { Array.Words: { } array } ||
                        index is not Word { Term: { } term, Width: 4 } ||
                        array.Width != elementLoad.Width)
                        return Stop("an array element read without a named word array and index");
                    if (linear) { stack.Add(new Word(null, array.Width)); continue; }
                    var callerIndex = !StoredMemory.IsMatch(term);
                    var name = array.Name + "Read" + pc;
                    var writes = PathSteps.Select(step => step switch
                    {
                        Access { Kind: AccessKind.Store, Field.Kind: ClassViews.FieldKind.Word } access => access,
                        CallStep call => call.Writes,
                        _ => null
                    }).OfType<Access>().Select(write =>
                    {
                        var key = (array, write.Object, write.Field);
                        if (!ArrayApart.TryGetValue(key, out var apart))
                            ArrayApart.Add(key, apart = "arrayApart" + ArrayApart.Count);
                        return (write, apart);
                    }).ToArray();
                    Steps.Add(new WordRead(array, $"({term} : W32).toNat", stores, name, writes, callerIndex,
                        elementLoad));
                    stack.Add(new Word($"{array.ElementsName}[({term} : W32).toNat]", array.Width));
                }
                else if (op is Code.Ldlen)
                {
                    switch (Pop())
                    {
                        case Values values:
                            Steps.Add(new ArrayUse(values.Array, stores, Length: true));
                            stack.Add(new Word($"(BitVec.ofNat 64 {values.Array.Length})", 8));
                            break;
                        case ArrayArgument array:
                            Steps.Add(new ElementAccess(array.Name, ElementKind.Length, stores));
                            var length = array.Name == Fresh?.Array ? $"{Fresh.Length}" : array.Name + "Length";
                            stack.Add(new Word($"(BitVec.ofNat 64 {length})", 8));
                            break;
                        default:
                            return Stop("`ldlen` of an array the outline cannot name");
                    }
                }
                else if (emitted.CallAt(pc) is { Kind: not CallKind.Tail } invocation)
                {
                    var index = invocation.Method;
                    // A contract read whole from the callee's body comes first, then a stub over words.
                    var callee = callees(index);
                    if (callee is null or { Open: true } && !linear && stubs?.Invoke(index) is { } stub)
                    {
                        var terms = new string[stub.Inputs.Length];
                        for (var position = terms.Length - 1; position >= 0; position--)
                        {
                            if (Pop() is not Word { Term: { } term } word || word.Width != stub.Widths[position])
                                return Stop($"a call to `{stub.Method.Name}` with a value the outline does not name");
                            terms[position] = term;
                        }
                        var input = terms.Length == 1 ? Operand(terms[0]) : $"({string.Join(", ", terms)})";
                        Steps.Add(new StubCall(stub, input, stores++, ++calls, location(pc), executed)
                            { Waiting = Waiting() });
                        stack.Add(new Word($"output{calls}", stub.Result));
                        continue;
                    }
                    bool NeedsContract(string reason) =>
                        Stop($"a call to method {index} {reason}, which `cil_contract_steps` composes through a " +
                            $"`MethodContract` you write and prove with `Holds Extracted.program {index}`");
                    if (callee is null)
                        return NeedsContract("whose contract the outline cannot state from its body");
                    if (callee.Effect is not null && (numericHomes || stores != 0 || splits != 0 ||
                        spec.Method.Body.Instructions[pc].Next?.OpCode.Code != Code.Ret))
                        return NeedsContract($"with a conditional effect of `{callee.Spec.Method.Name}` " +
                            "outside a direct return from a caller without local homes, prior effects or tests");
                    var arguments = new Item?[callee.Spec.Parameters.Length];
                    for (var position = arguments.Length - 1; position >= 0; position--) arguments[position] = Pop();
                    if (arguments.Any(argument => argument is Word { Term: null }) && !linear)
                        return Stop($"a call to `{callee.Spec.Method.Name}` with a value the outline does not name");
                    if (Call(callee, arguments) is { } reason) return Stop(reason);
                    Steps[^1] = (CallStep)Steps[^1] with { Waiting = Waiting() };
                    var width = callee.Spec.Result is { Width: 8 } ? 8 : 4;
                    if (callee.Open)
                    {
                        // The caller learns of the result only what the contract's `post` states.
                        var inputs = arguments.Select(argument => argument switch
                        {
                            Instance instance => instance.Object.Name,
                            Word { Term: { } term } => term,
                            _ => null
                        }).ToArray();
                        if (inputs.Any(input => input is null))
                            return Stop($"a call to `{callee.Spec.Method.Name}` with a value the outline cannot " +
                                "name");
                        Steps[^1] = (CallStep)Steps[^1] with
                        {
                            Input = inputs.Length == 1 ? Operand(inputs[0]!) : $"({string.Join(", ", inputs)})",
                            Where = location(pc)
                        };
                        stack.Add(new Word($"output{calls}", width));
                    }
                    else if (callee.Walk.Returned is { } returned)
                    {
                        var call = (CallStep)Steps[^1];
                        stack.Add(new Word(Substitute(returned, callee, arguments, Memory(call.FieldMemory),
                            call.Found), callee.Spec.Result is { Width: 8 } ? 8 : 4,
                            callee.Walk.returnedWord?.Literal ?? 0, callee.Walk.returnedWord?.Numeral ?? false));
                    }
                    else if (callee.Spec.Result is not null && !linear)
                        return Stop($"a call to `{callee.Spec.Method.Name}`, whose result the outline cannot name");
                    else if (callee.Spec.Result is not null)
                        stack.Add(new Word(null, callee.Spec.Result is { Width: 8 } ? 8 : 4));
                }
                // An array of a runtime class, such as `string[]`, is not stepped.
                else if (op is null && spec.Method.Body.Instructions[pc] is
                    { OpCode.Code: Code.Newarr, Operand: TypeReference element } && ReferenceArrays.Element(element) &&
                    LayoutEvidence.Scope(element) is var elementScope && elementScope != TypeTests.RuntimeScope)
                {
                    // Facts stated of the caller's memory carry into the fresh one only across this first write.
                    if (Pop() is not Word { Width: 4, Numeral: true, Literal: > 0 } count)
                        return Stop("`newarr` of a length that is not a positive literal");
                    if (linear || stores > 0 || calls > 0 || Fresh is not null)
                        return Stop("`newarr` after a write, a call or another allocation");
                    Fresh = new Allocation("fresh1", GenericEvidence.Quote(elementScope),
                        GenericEvidence.ClassName(element), (int)count.Literal, stores);
                    Steps.Add(Fresh);
                    stores++;
                    stack.Add(new ArrayArgument(Fresh.Array));
                }
                else if (op is Code.Ldelem_Ref)
                {
                    if (Pop() is not Word index || Pop() is not ArrayArgument array || Index(index) is not { } at)
                        return Stop("`ldelem.ref` of an array or index the outline cannot name");
                    if ((Outside(array.Name, at) ?? Unseparated(array.Name, at)) is { } reason) return Stop(reason);
                    var slot = Slot(array.Name, at.Term);
                    // The element holds what this path last stored into it, or what it held in the caller's memory.
                    if (PathSteps.OfType<ElementAccess>().LastOrDefault(access => access.Kind == ElementKind.Store &&
                        access.Slot == slot) is { } written)
                    {
                        Item reread = written switch
                        {
                            { Target: { } target } => new Instance(target),
                            { Value: ".null" } => new Null(),
                            _ => new Opaque(written.Value!, written.Formed!)
                        };
                        if (reread is Opaque opaque && CallWrote) return Stop(Uncarried(opaque));
                        Steps.Add(written with { Kind = ElementKind.Load, Stores = stores, Reread = true });
                        stack.Add(reread);
                        continue;
                    }
                    // Every element of a fresh array holds null until a store.
                    if (array.Name == Fresh?.Array)
                    {
                        Steps.Add(new ElementAccess(array.Name, ElementKind.Load, stores, at.Term, ".null", Slot: slot,
                            Reread: true, LiteralIndex: at.Literal is not null));
                        stack.Add(new Null());
                        continue;
                    }
                    var held = new Opaque($"(ReferenceArray.of initial {array.Name} {at.Term})",
                        slot + "Forms.formed");
                    if (CallWrote) return Stop(Uncarried(held));
                    Steps.Add(new ElementAccess(array.Name, ElementKind.Load, stores, at.Term, held.Term,
                        Formed: held.Formed, Slot: slot, LiteralIndex: at.Literal is not null));
                    stack.Add(held);
                }
                else if (op is Code.Stelem_Ref)
                {
                    var value = Pop();
                    if (Pop() is not Word index || Pop() is not ArrayArgument array || Index(index) is not { } at)
                        return Stop("`stelem.ref` into an array or at an index the outline cannot name");
                    if ((Outside(array.Name, at) ?? Unseparated(array.Name, at)) is { } reason) return Stop(reason);
                    if (value is Opaque late && CallWrote) return Stop(Uncarried(late));
                    var slot = Slot(array.Name, at.Term);
                    ElementAccess? stored = value switch
                    {
                        Instance target => new(array.Name, ElementKind.Store, stores, at.Term,
                            $"(.address {target.Object.Name})", target.Object, Slot: slot,
                            LiteralIndex: at.Literal is not null),
                        Null => new(array.Name, ElementKind.Store, stores, at.Term, ".null", Slot: slot,
                            LiteralIndex: at.Literal is not null),
                        Opaque opaque => new(array.Name, ElementKind.Store, stores, at.Term, opaque.Term,
                            Formed: opaque.Formed, Slot: slot, LiteralIndex: at.Literal is not null),
                        _ => null
                    };
                    if (stored is null) return Stop("`stelem.ref` of a value the outline cannot name");
                    // One premise names what each element's store must pass, so every path stores the same value.
                    if (Stored.TryGetValue(slot, out var other) && other != stored.Value)
                        return Stop($"a second value stored into `{slot}`, which the statement names one store of");
                    Stored[slot] = stored.Value!;
                    Steps.Add(stored);
                    fieldMemory = ++stores;
                }
                else if (op == Code.Nop) { }
                else if (throws && !linear && op is Code.Throw)
                {
                    Steps.Add(new Thrown(location(pc)));
                    return true;
                }
                else if (op is Code.Ret)
                {
                    if (spec.Result is not null)
                    {
                        var result = Pop();
                        Returned = result switch
                        {
                            Word word when !spec.Result.Boolean && !spec.Result.Object && !spec.Result.Array =>
                                word.Term,
                            Instance instance when spec.Result.Object => $"(.address {instance.Object.Name})",
                            Opaque opaque when spec.Result.Object => opaque.Term,
                            Null when spec.Result.Object => ".null",
                            Values values when spec.Result.Array => values.Array.View,
                            _ => null
                        };
                        returnedWord = Returned is not null ? result as Word : null;
                        // The return checks a returned array in the memory it leaves.
                        if (result is Values returned && spec.Result.Array)
                            Steps.Add(new ArrayUse(returned.Array, stores));
                        // A computed word the outline does not name still leaves the result to the postcondition.
                        if (Returned is null && result is not Word { Term: null })
                            return Stop("a result the outline cannot name");
                    }
                    if (!linear) return true;
                }
                else return Stop(", which the outline does not step", showInstruction: true);
            }
            if (linear) return true;
            Stopped = "the end of the body without a return";
            return false;
        }

        /// <summary>Records a call: what its precondition needs of the objects passed and of those their
        /// reference fields hold, and its store as a store of the caller's object; the reason when an argument
        /// or a held object is not one the outline names.</summary>
        string? Call(Callee callee, Item?[] arguments)
        {
            var name = callee.Spec.Method.Name;
            var needs = new List<Access>();
            var live = new List<Reached>();
            var found = new List<FieldTarget>();
            var objects = new Dictionary<Reached, Reached>();
            Access? writes = null;
            string? Need(Reached reached, Reached passed)
            {
                foreach (var access in callee.Walk.Accesses.Where(access =>
                    access.Object == reached && access.Kind is AccessKind.Load or AccessKind.Store))
                {
                    var field = passed.Fields.FirstOrDefault(field => field.Lean == access.Field.Lean);
                    if (field is null) return $"a call to `{name}` on a field the caller cannot name";
                    var owned = callee.Walk.Accesses.Any(other => other.Object == access.Object &&
                        other.Field == access.Field && other.Kind == AccessKind.Store);
                    if (needs.Any(need => need.Object == passed && need.Field == field)) continue;
                    needs.Add(new Access(passed, field, owned ? AccessKind.Own : AccessKind.Read, false, stores));
                }
                live.Add(passed);
                objects[reached] = passed;
                return null;
            }
            for (var position = 0; position < arguments.Length; position++)
            {
                var parameter = callee.Spec.Parameters[position];
                if (parameter.Shape != ParameterShape.Object) continue;
                if (arguments[position] is not Instance instance)
                    return $"a call to `{name}` with an object the outline cannot name";
                if (Need(callee.Walk.Objects.First(reached => reached.Name == parameter.Name), instance.Object)
                    is { } reason) return reason;
            }
            foreach (var target in callee.Targets)
            {
                var load = callee.Walk.Accesses.First(access => access.Target == target);
                var holder = objects[load.Object];
                var field = holder.Fields.FirstOrDefault(field => field.Lean == load.Field.Lean);
                if (field is null || Holding(holder, field, target.Fields) is not { } holding)
                    return $"a call to `{name}` that loads `{load.Field.Lean}`, whose object the caller names " +
                        "only before any write or right after storing it";
                if (holding.Bound)
                    needs.Add(new Access(holder, field, AccessKind.Load, false, stores, Target: holding.Found.Target));
                if (Need(target, holding.Found.Target) is { } reason) return reason;
                found.Add(holding.Found);
            }
            if (callee.Store is { } store)
            {
                var owner = objects[store.Object];
                if (owner.Holder is not null) return $"a call to `{name}` that writes an object a field holds";
                writes = new Access(owner, owner.Fields.First(field => field.Lean == store.Field.Lean),
                    AccessKind.Store, false, stores,
                    store.Value is null ? null : Substitute(store.Value, callee, arguments,
                        Memory(fieldMemory), []),
                    store.Target is null ? null : objects[store.Target], Called: true);
            }
            Steps.Add(new CallStep(callee, stores, fieldMemory,
                [.. needs], [.. live.Distinct()], writes, ++calls, [.. found],
                [.. objects.Select(pair => (pair.Key, pair.Value))]) { Executed = executed });
            if (writes is not null) fieldMemory = ++stores;
            else stores++;
            return null;
        }

        /// <summary>The object `holder`'s reference `field` holds in the current memory and the fact that says
        /// so: the last store's `held` fact at its write `Written` when it stored that field, or before any write a
        /// target the statement binds.</summary>
        (FieldTarget Found, bool Bound)? Holding(Reached holder, ViewField field, ViewField[] fields)
        {
            if (stores > 0)
            {
                var last = PathSteps.Select(step => step switch
                {
                    Access { Kind: AccessKind.Store } access => access,
                    CallStep call => call.Writes,
                    ElementAccess { Kind: ElementKind.Store } element => (object)element,
                    Allocation allocation => allocation,
                    _ => null
                }).OfType<object>().LastOrDefault();
                // Only calls that store nothing may follow that store, so its fact carries to the current memory.
                return last is Access { Target: { } stored } access && access.Object == holder && access.Field == field
                    ? (new(stored, $"held{access.Stores + 1}", holder, field, access.Stores + 1), false) : null;
            }
            var name = holder.Name + Capitalized(field.Stem);
            var reached = Objects.FirstOrDefault(other => other.Name == name + "Target");
            if (reached is null)
                Objects.Add(reached = new Reached(name + "Target", fields, name + "Held", holder.Name));
            return (new(reached, reached.Held!, holder, field), true);
        }

        /// <summary>A callee's term over its parameters, the objects it loads and its initial memory, in the
        /// caller's names and memory.</summary>
        static string Substitute(string term, Callee callee, Item?[] arguments, string memory,
            FieldTarget[] found)
        {
            var names = callee.Spec.Parameters.Select((parameter, position) => (parameter.Name,
                Value: arguments[position] switch
                {
                    Word { Term: { } named } => named,
                    Instance instance => instance.Object.Name,
                    _ => parameter.Name
                })).Concat(callee.Targets.Zip(found, (target, passed) => (target.Name, passed.Target.Name)))
                .Append(("initial", memory)).ToDictionary(pair => pair.Item1, pair => pair.Item2);
            return UnqualifiedName.Replace(term,
                match => names.TryGetValue(match.Value, out var value) ? value : match.Value);
        }

        internal static string Memory(int stores) => stores == 0 ? "initial" : $"stored{stores}";

        static string Unformed(Opaque opaque) =>
            $"a use of `{opaque.Term}` after a store, whose reference the statement forms only in the caller's memory";

        /// <summary>A call on this path wrote memory, across which no reference outside the model is known to
        /// form, since its contract keeps only allocations older than its caller's.</summary>
        bool CallWrote => PathSteps.Any(step => step is CallStep { Writes: not null });

        static string Uncarried(Opaque opaque) =>
            $"a use of `{opaque.Term}` after a call that writes, across which the statement's formation of it " +
            "does not carry";

        /// <summary>Why the facts of element `index` of `array` do not carry across this path's element stores:
        /// one into another array, which may be the same one, or one at an index not provably different.</summary>
        string? Unseparated(string array, ElementIndex at)
        {
            foreach (var store in PathSteps.OfType<ElementAccess>().Where(access => access.Kind == ElementKind.Store))
            {
                if (store.Array != array)
                    return $"an access of `{array}` after a store into `{store.Array}`, which may be the same array";
                if (store.Index != at.Term && !(store.LiteralIndex && at.Literal is not null))
                    return $"an access of element `{at.Term}` of `{array}` after a store into element " +
                        $"`{store.Index}`, which the statement cannot tell apart";
            }
            return null;
        }

        /// <summary>The element facts of `array`, with the index each names.</summary>
        internal (string Slot, string Index)[] SlotsOf(string array) =>
            [.. Slots.Where(pair => pair.Key.Array == array).Select(pair => (pair.Value, pair.Key.Index))];

        /// <summary>Why element `index` of the fresh array is not one its proof names: an index that is not a
        /// literal inside its length, which may throw.</summary>
        string? Outside(string array, ElementIndex at) =>
            array == Fresh?.Array && !(at.Literal < Fresh.Length)
                ? $"an element `{at.Term}` of `{array}` not provably inside its {Fresh.Length} elements" : null;

        /// <summary>The element number a named int32 index selects, as the CLR reads it: unsigned.</summary>
        static ElementIndex? Index(Word index) => index switch
        {
            { Width: not 4 } or { Term: null } => null,
            { Numeral: true } => new(index.Term, index.Literal),
            { Literal: < 0 } => null,
            { Term: var term } => new(term + ".toNat")
        };

        /// <summary>The term naming an element number, and the number itself when it is a literal.</summary>
        sealed record ElementIndex(string Term, long? Literal = null);

        /// <summary>The fact naming element `index` of `array`, numbered in the order the body reaches them.
        /// </summary>
        string Slot(string array, string index)
        {
            if (Slots.TryGetValue((array, index), out var name)) return name;
            name = $"{array}Slot{Slots.Keys.Count(key => key.Array == array) + 1}";
            Slots[(array, index)] = name;
            return name;
        }

        const string Uncompared = " of a reference with a value the outline cannot name";

        /// <summary>The equation a reference test decides, or null when an operand is not a reference the outline
        /// names or a store has come first, since the statement forms each reference in the caller's memory.
        /// </summary>
        string? Compared(Item? left, Item? right)
        {
            if (stores > 0) return null;
            static string? Term(Item? item) => item switch
            {
                Opaque opaque => opaque.Term[1..^1],
                Null => ".null",
                Instance instance => $"(.address {instance.Object.Name})",
                _ => null
            };
            // The opaque operand comes first, so the equation elaborates at `ManagedReference`.
            return (Term(left), Term(right)) is ({ } first, { } second)
                ? left is Opaque ? $"{first} = {second}" : $"{second} = {first}" : null;
        }

        static ViewField? Field(Instance instance, ClassViews.FieldOperation operation) => instance.Object.Fields
            .FirstOrDefault(field => field.Offset == operation.Offset && field.Kind == operation.Kind &&
                field.Width == operation.Width);

        /// <summary>The statement's facts about the reached objects: each is live, a target is what its field
        /// holds, and each field the body touches is `Owned` when it or a callee stores it and `Readable`
        /// otherwise.</summary>
        IEnumerable<Access> Touches =>
            Accesses.Concat(Flattened.OfType<CallStep>().Select(call => call.Writes).OfType<Access>());

        /// <summary>Whether the statement asks `Owned` of the field: the body or a callee stores it.</summary>
        internal bool Owns(Reached reached, ViewField field) => Touches.Any(access => access.Object == reached &&
            access.Field == field && access.Kind is AccessKind.Store or AccessKind.Own);

        internal ObjectPlan Plan()
        {
            var plan = new ObjectPlan();
            var all = Touches.ToArray();
            foreach (var array in Arrays.Where(array => array.Words is not null))
            {
                var whole = all.Any(access => access.Kind == AccessKind.Store && access.Array == array);
                var length = Flattened.OfType<ArrayUse>().Any(use => use.Array == array && use.Length);
                if (!whole && !length) continue;
                plan.Targets.Add((array.Name, "Reference"));
                plan.Premises.Add((array.Words!.Name + "Reference",
                    $"{array.View}.reference = .address {array.Name}"));
                if (whole)
                    plan.Premises.Add((array.Whole, $"WholeArray initial {array.Element} {array.Name} {array.Length}"));
            }
            foreach (var read in Flattened.OfType<WordRead>().Where(read => read.CallerIndex)
                .DistinctBy(read => read.Name))
                plan.Premises.Add((read.Name + "Bound", $"{read.Index} < {read.Array.ElementsName}.length"));
            foreach (var (array, write, apart) in Flattened.OfType<WordRead>()
                .SelectMany(read => read.Writes.Select(write => (read.Array, write.Write, write.Apart)))
                .DistinctBy(pair => pair.Apart))
                plan.Premises.Add((apart,
                    $"SpanApart {array.Name}.storage " +
                    $"({write.Field.Lean}.entry {write.Object.Name})"));
            foreach (var reached in Objects)
            {
                if (reached.Holder is not null)
                {
                    plan.Targets.Add((reached.Name, "Reference"));
                    var holder = all.First(access => access.Target == reached && access.Kind == AccessKind.Load);
                    plan.Premises.Add((reached.Held!,
                        $"{holder.Field.Lean}.of initial {holder.Object.Name} = .address {reached.Name}"));
                }
                plan.Premises.Add((reached.Name + "Live", $"LiveObject initial {reached.Name}"));
                foreach (var field in reached.Fields)
                {
                    var touched = all.Where(access => access.Object == reached && access.Field == field).ToArray();
                    if (touched.Length == 0) continue;
                    var owned = touched.Any(access => access.Kind is AccessKind.Store or AccessKind.Own);
                    plan.Premises.Add((Fact(reached, field),
                        $"{field.Lean}.{(owned ? "Owned" : "Readable")} initial {reached.Name}"));
                    if (owned) plan.Entries.Add($"{field.Lean}.entry {reached.Name}");
                    if (touched.Any(access => access.Opaque))
                        plan.Premises.Add((Fact(reached, field) + "Forms",
                            $"{field.Lean}.Forms initial {reached.Name}"));
                }
            }
            // An array a field holds is bound by the statement, which assumes it whole.
            foreach (var held in Arrays.Where(array => array.Holder is not null))
            {
                plan.Targets.Add((held.Name, "Reference"));
                plan.Targets.Add((held.Length, "Nat"));
                plan.Premises.Add((held.Held!,
                    $"{held.Field!.Lean}.of initial {held.Holder!.Name} = .address {held.Name}"));
                plan.Premises.Add((held.Whole, $"WholeArray initial {held.Element} {held.Name} {held.Length}"));
            }
            var elements = Flattened.OfType<ElementAccess>().ToArray();
            foreach (var array in spec.Arrays)
            {
                var shape = $"{array.Name} {array.ElementName} {array.LengthName}";
                var touched = elements.Where(access => access.Array == array.Name && access.Slot is not null)
                    .GroupBy(access => access.Slot!).ToArray();
                if (touched.Length == 0)
                    plan.Premises.Add((array.Name + "Live", $"ReferenceArray.Live initial {shape}"));
                foreach (var slot in touched)
                {
                    var index = slot.First().Index;
                    var owned = slot.Any(access => access.Kind == ElementKind.Store);
                    plan.Premises.Add((slot.Key,
                        $"ReferenceArray.{(owned ? "Owned" : "Readable")} initial {shape} {index}"));
                    if (slot.Any(access => access.Kind == ElementKind.Load && !access.Reread))
                        plan.Premises.Add((slot.Key + "Forms", $"ReferenceArray.Forms initial {array.Name} {index}"));
                    if (slot.FirstOrDefault(access => access.Storable is not null) is { } store)
                        plan.Premises.Add((store.Storable!,
                            $"storableIn initial {array.ElementName} {store.Value} = .ok ()"));
                    if (owned) plan.Entries.Add($"ReferenceArray.entry {array.Name} {index}");
                }
            }
            // A fresh array is charged to the heap budget, and its elements are no memory of the caller's.
            foreach (var made in Flattened.OfType<Allocation>().DistinctBy(made => made.Array))
            {
                plan.Premises.Add((made.Array + "Budget", $"CIL.objectFieldSlot * {made.Length} ≤ initial.heapBudget.getD (CIL.objectFieldSlot * {made.Length})"));
                foreach (var store in elements
                    .Where(access => access.Array == made.Array && access.Storable is not null)
                    .DistinctBy(access => access.Slot))
                    plan.Premises.Add((store.Storable!, $"storableIn initial {made.Element} {store.Value} = .ok ()"));
            }
            return plan;
        }

        internal static string Fact(Reached reached, ViewField field) => reached.Name + Capitalized(field.Stem);

        /// <summary>The fact an array argument's location and formation are read from: its first element
        /// fact, or its `Live` premise when the body touches no element.</summary>
        internal string ArrayFact(string array) => Flattened.OfType<ElementAccess>()
            .FirstOrDefault(access => access.Array == array && access.Slot is not null)?.Slot ?? array + "Live";
    }

    static string Capitalized(string name) => char.ToUpperInvariant(name[0]) + name[1..];

    /// <summary>A term's words, keeping each short innermost parenthesized group such as `(by decide)` whole, as
    /// parts the writer may wrap between. A longer group splits so no part outgrows the line.</summary>
    static string[] Terms(this string term) =>
        Spaced(InnermostGroup
            .Replace(term, group => group.Length <= ShortGroup ? group.Value.Replace(' ', Glue) : group.Value));

    /// <summary>A term broken at its spaces, except those inside a name between guillemets.</summary>
    static string[] Spaced(string term) =>
        [.. QuotedName.Replace(term, name => name.Value.Replace(' ', Glue))
            .Split(' ').Select(part => part.Replace(Glue, ' '))];

    const int ShortGroup = 40;
    const char Glue = '\u0001';

    [GeneratedRegex(@"\([^()]*\)")]
    private static partial Regex InnermostGroup { get; }

    [GeneratedRegex("«[^»]*»")]
    private static partial Regex QuotedName { get; }

    [GeneratedRegex(Unquoted + @"(?<![.\w])stored\d+\b")]
    private static partial Regex StoredMemory { get; }

    [GeneratedRegex(Unquoted + @"(?<![.\w])initial\b")]
    private static partial Regex InitialMemory { get; }

    /// <summary>A contract read from a callee's body. An open contract may test named words and
    /// call a pure leaf or write a word on one returning side.</summary>
    static Callee? Summarize(Extraction extraction, int index, string name, FieldViews views, bool splits = false,
        Func<int, Callee?>? inner = null)
    {
        var method = extraction.Methods[index];
        try
        {
            var names = new Names(extraction.Naming);
            var receiver = method.HasThis ? new[] { Receiver(method, names, views) } : [];
            var parameters = receiver.Concat(method.Parameters.Select(parameter =>
                Describe(method, parameter, names, views, extraction.Architecture))).ToArray();
            if (parameters.Any(parameter => parameter.Shape is not (ParameterShape.Object or ParameterShape.Scalar)))
                return null;
            var spec = new Specification(method, parameters, DescribeResult(method, extraction.Architecture), true,
                true);
            var walk = new ObjectWalk(spec, extraction.Emitted[index], views, inner ?? (_ => null),
                extraction.Emitted[index].Frame.IndexParameterHomes(),
                numericHomes: HasNumericObjectHomes(method), throws: splits, methodIndex: index);
            // A contract states reference stores only of objects the callee reaches, and its caller cannot give
            // it the premise that a reference outside the model forms; it states no array a field holds.
            if (!walk.Run(pc => Location(method, pc)) ||
                walk.Arrays.Count > 0 ||
                walk.Accesses.Any(access => access.Opaque || access.Kind == AccessKind.Store &&
                    access.Field.Kind == ClassViews.FieldKind.Reference && access.Target is null) ||
                spec.Result is { Boolean: true } or { Object: true } or { Array: true })
                return null;
            // Each side of a test returns its own word, so the contract names no one result.
            if (walk.Steps.Any(step => step is Split))
            {
                if (!splits || spec.Result is null || walk.Objects.Any(reached => reached.Holder is not null))
                    return null;
                if (!walk.Flattened.Any(step => step is CallStep) &&
                    walk.Accesses.All(access => access.Kind == AccessKind.Load))
                    return new Callee(index, name, spec, walk, walk.Plan(), Open: true);
                if (walk.NumericHomes || walk.Steps is not [Split test] ||
                    BranchEffect.From(test) is not { } effect) return null;
                return new Callee(index, name, spec, walk, walk.Plan(), Open: true, Effect: effect);
            }
            if (walk.Flattened.Any(step => step is CallStep)) return null;
            if (walk.Accesses.Count(access => access.Kind == AccessKind.Store) >
                    (walk.Objects.Any(reached => reached.Holder is not null) ? 0 : 1) ||
                StoredMemory.IsMatch(walk.Returned ?? "") ||
                (spec.Result is not null && walk.Returned is null))
                return null;
            return new Callee(index, name, spec, walk, walk.Plan());
        }
        catch (NotSupportedException)
        {
            return null;
        }
    }

    /// <summary>Binds the actual numeric local homes and caller-relative frame facts of an object method.</summary>
    static void ObjectEntry(Writer lean, Specification spec, string name, string method)
    {
        var arrays = spec.Parameters.Where(parameter => parameter.Shape == ParameterShape.WordArray).ToArray();
        lean.Wrapped($"bind_entry {name}", new[] { "(memory : Memory)" }
            .Concat(spec.Parameters.Select(parameter => $"({parameter.Name} : {parameter.Lean})"))
            .Concat(["(wellFormed : memory.WellFormed)"])
            .Concat(arrays.Select(array => $"({array.Name}Valid : {array.Name}.validate memory = .ok ())")),
            $":= Extracted.method{method}");
        lean.Line($"  with {spec.ArgumentValues} from memory");
        lean.Line("  allocating wellFormed");
        if (arrays.Length > 0)
            lean.Line($"  simplifying [{string.Join(", ", arrays.Select(array => array.Name + "Valid"))}]");
        lean.Line();
    }

    /// <summary>Gives a body with a loop the premises of the fields it and its callees touch of each object
    /// argument, `Owned` only where one of them stores, when a linear walk reads the whole body; otherwise the
    /// statement keeps a fact of every named field.</summary>
    static void LoopPlan(Extraction extraction, Specification spec, Body body)
    {
        if (!spec.Parameters.Any(parameter => parameter.Shape == ParameterShape.Object)) return;
        var views = new FieldViews(extraction);
        var names = new Names(extraction.Naming);
        var summaries = new Dictionary<int, Callee?>();
        Callee? Summary(int index) => summaries.TryGetValue(index, out var known) ? known
            : summaries[index] = Summarize(extraction, index, names.Claim("callee" + index, "callee" + index), views);
        var walk = new ObjectWalk(spec, body.Method, views, Summary,
            extraction.Emitted[0].Frame.IndexParameterHomes(), linear: true);
        if (walk.Run(pc => Location(spec.Method, pc)) && walk.Objects.All(reached => reached.Holder is null) &&
            walk.Arrays.Count == 0)
            spec.Plan = walk.Plan();
    }

    /// <summary>Writes a callee's contract and the proof that its body meets it; an open contract, which
    /// `caller` composes, leaves a hole in `pre`, in `post` and at each return of the proof.</summary>
    static void CalleeContract(Writer lean, Callee callee, string method, string? caller = null)
    {
        var spec = callee.Spec;
        var inputs = spec.Parameters;
        string Pattern(string body) => inputs.Length == 1 ? Used(inputs[0].Name, body)
            : "(" + string.Join(", ", inputs.Select(input => Used(input.Name, body))) + ")";
        // An open contract may refer to any input in its author-supplied body.
        string Used(string name, string body) =>
            SorryToken.IsMatch(body) || MentionsParameter(body, name)
                ? name : "_";
        var inputType = inputs.Length == 1 ? inputs[0].Lean
            : "(" + string.Join(" × ", inputs.Select(input => input.Lean)) + ")";
        var outputType = spec.Result?.Lean ?? "Unit";
        var arguments = "[" + string.Join(", ", inputs.Select(input => input.Shape == ParameterShape.Object
            ? $".object (.address {input.Name})" : $".scalar ({ScalarConstructor(input.Width)} {input.Name})")) + "]";
        // `pre` requires a reference field to hold an object. `post` describes that object, which the
        // caller identifies through its own field relation.
        var targets = callee.Targets;
        var premises = callee.Walk.NumericHomes
            ? new List<(string Name, string Statement)> { ("wellFormed", "initial.WellFormed") }
                .Concat(callee.Plan.Premises).ToList() : callee.Plan.Premises;
        var bound = premises.FindIndex(premise => targets.Any(target => target.Held == premise.Name));
        string Conjunction(IEnumerable<(string Name, string Statement)> parts) => string.Join(" ∧ ",
            parts.Select(premise => InitialMemory.Replace(premise.Statement, "memory")));
        var binders = string.Join(" ", targets.Select(target => target.Name));
        var pre = bound < 0 ? Conjunction(premises)
            : $"{Conjunction(premises.Take(bound))} ∧ ∃ {binders}, {Conjunction(premises.Skip(bound))}";
        var footprint = "[" + string.Join(", ", callee.Plan.Entries) + "]";
        var store = callee.Store;
        var effects = new List<string>();
        if (store is null && !callee.Walk.NumericHomes) effects.Add("final = initial.enterActivation");
        else if (store is not null) effects.Add(store.Field.Kind == ClassViews.FieldKind.Reference
            ? $"{store.Field.Lean}.Holds final {store.Object.Name} (.address {store.Target!.Name})"
            : $"{store.Field.Lean}.Holds final {store.Object.Name} {store.Value}");
        var held = targets.Select(target => premises.First(premise => premise.Name == target.Held).Statement)
            .ToArray();
        if (callee.Walk.Returned is { } returned)
            effects.Add(string.Concat(targets.Select((target, position) => $"∀ {target.Name}, {held[position]} → "))
                + $"result = {returned}");
        var post = effects.Count == 0 ? "True" : string.Join(" ∧ ", effects);
        if (callee.Open)
        {
            pre = pre.Length == 0 ? "sorry" : pre + " ∧ sorry";
            post = callee.Effect?.Post ??
                (callee.Walk.NumericHomes ? "sorry" : "final = initial.enterActivation ∧ sorry");
        }
        if (callee.Walk.NumericHomes) ObjectEntry(lean, spec, callee.Name + "Entry", method);
        if (callee.Open)
        {
            lean.Quiet();
            lean.Doc($"`{spec.Method.Name}`, method {method} of the extraction, as `{caller}` calls it: `pre` asks " +
                "the facts its body needs; replace the `sorry` of `pre` with what else the caller " +
                "must guarantee, or `True`, and the `sorry` of `post` with what the caller learns of `result`. " +
                (callee.Effect is not null ? "The test determines the effect on the caller's memory."
                    : callee.Walk.NumericHomes ? "The helper stores nothing, and its locals take homes in the memory."
                    : "The helper reserves its activation identity and leaves caller storage unchanged."));
        }
        if (!callee.Open)
            lean.Doc($"`{spec.Method.Name}` as the outline reads its body: it needs the facts of `pre`, writes " +
                "only `footprint` and leaves `post`.");
        lean.Wrapped($"def {callee.Name}Contract : MethodContract", [.. Spaced(inputType), outputType], "where");
        lean.Line($"  args := fun {Pattern(arguments)} => {arguments}");
        lean.Line(spec.Result is { } result ? $"  results result := [{result.Encode("result")}]" : "  results _ := []");
        // A term that fits on its own continuation line stays whole; a longer one breaks at its spaces.
        static string[] Parts(string term) => term.Length + 6 <= 100 ? [term] : Spaced(term);
        lean.Wrapped($"  pre := fun {Pattern(pre)} {Used("memory", pre)} =>", Parts(pre.Length == 0 ? "True" : pre),
            "");
        lean.Wrapped($"  footprint := fun {Pattern(footprint)} =>", [footprint], "");
        lean.Wrapped($"  post := fun {Pattern(post)} {Used("initial", post)} {Used("final", post)} " +
            $"{(spec.Result is null ? "_" : "result")} =>", Parts(post), "");
        lean.Line();
        lean.Doc($"`{spec.Method.Name}` meets its contract; callers use only the contract.");
        lean.Line($"theorem {callee.Name}_holds : {callee.Name}Contract.Holds Extracted.program {method} := by");
        var names = inputs.Select(input => input.Name).ToArray();
        var obtained = premises.Select(premise => premise.Name).ToList();
        if (bound >= 0) obtained.InsertRange(bound, targets.Select(target => target.Name));
        // What the author adds to an open `pre` stays `permitted`, after the facts the body needs.
        if (callee.Open && obtained.Count > 0) obtained.Add("permitted");
        static string Tuple(IList<string> parts) =>
            parts.Count == 1 ? parts[0] : "⟨" + string.Join(", ", parts) + "⟩";
        lean.Line($"  rintro {Tuple(names)} initial permitted");
        lean.Line($"  dsimp only [{callee.Name}Contract] at *");
        if (obtained.Count == 1) lean.Line($"  have {obtained[0]} := permitted");
        else if (obtained.Count > 1)
            lean.Wrapped("  obtain", obtained.Select((part, index) => (index == 0 ? "⟨" : "") + part +
                (index + 1 < obtained.Count ? "," : "⟩ :=")), "permitted");
        var resulting = targets.Length > 0 ? "?_" : "rfl";
        var proof = store is null
            ? callee.Walk.Returned is null ? "rfl" : $"⟨rfl, {resulting}⟩"
            : callee.Walk.Returned is null ? "held1" : $"⟨held1, {resulting}⟩";
        if (callee.Walk.NumericHomes)
        {
            var heldStore = store is null ? null : $"held{store.Stores + 1}Final";
            proof = heldStore is null ? callee.Walk.Returned is null ? "True.intro" : resulting
                : callee.Walk.Returned is null ? heldStore : $"⟨{heldStore}, {resulting}⟩";
        }
        foreach (var target in targets) lean.Line($"  have {target.Held}Caller := {target.Held}");
        ObjectBody(lean, spec, callee.Walk, "simp", new Returning(callee.Name + "Contract",
            spec.Result is null, callee.Open ? "?_" : proof, callee.Open, !callee.Walk.NumericHomes, callee.Effect),
            callee.Name + "Entry");
        if (callee.Walk.Returned is not null && targets.Length > 0)
        {
            // Each field relation identifies the same object in `post` and the body proof.
            lean.Line("  intro " + string.Join(" ", targets.Select((_, position) => $"_ found{position + 1}")));
            for (var position = 0; position < targets.Length; position++)
                lean.Line($"  cases {targets[position].Held}Caller.symm.trans found{position + 1}");
            lean.Line("  rfl");
        }
        lean.Line();
        lean.Line($"#print axioms {callee.Name}_holds");
        lean.Line();
    }

    /// <summary>The proof of a body over objects: each store through `Owned.store`, each call through its
    /// callee's contract, the facts of later accesses carried across the writes before them, each split by
    /// cases on its test, and each path's run stepped with every access's facts. An entry leaves each path's
    /// postcondition as a hole; a callee's proof closes its contract's `Returns` with `returns`.</summary>
    static void ObjectBody(Writer lean, Specification spec, ObjectWalk walk, string widen,
        Returning? returns = null, string entry = "objectEntry")
    {
        var known = new Dictionary<(string Key, int Stores), string>();
        var entryEqualities = new List<string>();
        var entryFields = new Dictionary<string, ViewField>();
        foreach (var reached in walk.Objects)
        {
            known[(reached.Name + "Live", 0)] = reached.Name + "Live";
            foreach (var field in reached.Fields) known[(ObjectWalk.Fact(reached, field), 0)] =
                ObjectWalk.Fact(reached, field);
        }
        // A carried element fact also states what the element holds, starting from what it held in `initial`.
        var elements = walk.Flattened.OfType<ElementAccess>().Where(access => access.Slot is not null).ToArray();
        // Every element of a fresh array is owned, so its fact is a `Holds` from the allocation on.
        var fresh = walk.Flattened.OfType<Allocation>().Select(made => made.Array).ToHashSet();
        var owned = elements.Where(access => access.Kind == ElementKind.Store || fresh.Contains(access.Array))
            .Select(access => access.Slot!).ToHashSet();
        foreach (var slot in elements.Select(access => access.Slot!).Distinct())
            known[(slot + "At", 0)] = owned.Contains(slot) ? $"({slot}.holds)" : $"({slot}.reads)";
        foreach (var array in spec.Arrays)
            known[(array.Name + "Live", 0)] = walk.ArrayFact(array.Name) is var fact && fact == array.Name + "Live"
                ? fact : fact + ".toLive";
        foreach (var array in walk.Arrays) known[(array.Whole, 0)] = array.Whole;
        foreach (var array in spec.Parameters.Where(array => array.Shape == ParameterShape.WordArray))
            known[(array.Name + "Valid", 0)] = array.Name + "Valid";
        // Entry leaves the caller's storage as it was, so a body that only reads steps with the caller's facts and
        // needs only that each argument forms there; a write needs every fact restated at the entered memory.
        var readsOnly = walk.Flattened.All(step => step is Access { Kind: AccessKind.Load } or ArrayUse or WordRead
            or ElementAccess { Kind: not ElementKind.Store });
        if (!walk.NumericHomes && readsOnly)
        {
            // Entry checks that the arguments form, never an object that a field holds.
            foreach (var live in walk.Objects.Where(reached => reached.Holder is null)
                .Select(reached => reached.Name + "Live"))
            {
                lean.Line($"  have {live}Caller := {live}.formed");
                entryEqualities.Add(live + "Caller");
            }
            foreach (var array in spec.Arrays)
            {
                lean.Line($"  have {array.Name}Caller := {known[(array.Name + "Live", 0)]}.formed");
                entryEqualities.Add(array.Name + "Caller");
            }
        }
        else if (!walk.NumericHomes)
        {
            const string framed = "(Confined.enterActivation [] initial)";
            var premises = walk.Plan().Premises;
            foreach (var reached in walk.Objects)
            {
                var live = reached.Name + "Live";
                if (reached.Holder is null)
                {
                    lean.Line($"  have {live}Caller := {live}.formed");
                    entryEqualities.Add(live + "Caller");
                }
                lean.Wrapped($"  have {live} :=", [$"{live}.after_confined", framed], "");
                foreach (var field in reached.Fields)
                {
                    var fact = ObjectWalk.Fact(reached, field);
                    if (!premises.Any(premise => premise.Name == fact)) continue;
                    lean.Wrapped($"  have {fact}Entered :=", [$"{fact}.frame", framed, "(by simp)"], "");
                    lean.Line($"  have {fact} := {fact}Entered.1");
                    entryEqualities.Add(fact + "Entered.2");
                    entryFields.Add(fact + "Entered.2", field);
                    var source = $"{field.Lean}.of initial {reached.Name} = ";
                    foreach (var (held, _) in premises.Where(p =>
                            p.Statement.StartsWith(source, StringComparison.Ordinal)))
                        lean.Wrapped($"  have {held} :=", [$"{fact}Entered.2.trans", held], "");
                    if (premises.Any(p => p.Name == fact + "Forms"))
                    {
                        lean.Line($"  have {fact}CallerForms := {fact}Forms.formed");
                        entryEqualities.Add(fact + "CallerForms");
                        lean.Wrapped($"  have {fact}ValueForms :=", ["(formObject_enterActivation initial _).trans",
                            fact + "CallerForms"], "");
                        known[(fact + "Forms", 0)] = fact + "ValueForms";
                        lean.Wrapped($"  have {fact}Forms :", [$"{field.Lean}.Forms", "initial.enterActivation",
                            reached.Name], ":= by");
                        lean.Line(
                            $"    simpa only [ReferenceField.Forms, {fact}Entered.2, formObject_enterActivation]");
                        lean.Line($"      using {fact}Forms");
                    }
                }
            }
            const string storable = "storableIn initial";
            foreach (var (name, statement) in premises.Where(p =>
                p.Statement.StartsWith(storable + " ", StringComparison.Ordinal)))
                lean.Wrapped($"  have {name} :",
                    (storable + ".enterActivation" + statement[storable.Length..]).Terms(), $":= {name}");
            // Entry forms each array argument in the caller's memory; the entered element fact below shadows
            // the caller's, so the caller's formation is kept under its own name.
            foreach (var array in spec.Arrays.Where(array => known[(array.Name + "Live", 0)] != array.Name + "Live"))
            {
                lean.Line($"  have {array.Name}Caller := {known[(array.Name + "Live", 0)]}.formed");
                entryEqualities.Add(array.Name + "Caller");
            }
            foreach (var access in elements.Where(access => !fresh.Contains(access.Array))
                .DistinctBy(access => access.Slot))
            {
                var slot = access.Slot!;
                lean.Wrapped($"  have {slot}Entered :=", [$"{slot}.frame", framed, "(by simp)"], "");
                var relation = owned.Contains(slot) ? "Holds" : "Reads";
                lean.Line($"  have {slot}AtEntry : ReferenceArray.{relation} _ _ _ _ _ _ := {slot}Entered");
                known[(slot + "At", 0)] = slot + "AtEntry";
                lean.Line($"  have {slot} := {slot}Entered.1");
                if (premises.Any(p => p.Name == slot + "Forms"))
                {
                    lean.Line($"  have {slot}CallerForms := {slot}Forms.formed");
                    entryEqualities.Add(slot + "CallerForms");
                    lean.Wrapped($"  have {slot}ValueForms :=", ["(formObject_enterActivation initial _).trans",
                        slot + "CallerForms"], "");
                    known[(slot + "Forms", 0)] = slot + "ValueForms";
                    lean.Wrapped($"  have {slot}Forms :", ["ReferenceArray.Forms", "initial.enterActivation",
                        access.Array, access.Index!], ":= by");
                    lean.Line($"    simpa only [ReferenceArray.Forms, {slot}Entered.2, formObject_enterActivation]");
                    lean.Line($"      using {slot}Forms");
                }
                entryEqualities.Add(slot + "Entered.2");
            }
            foreach (var array in spec.Arrays)
            {
                var key = (array.Name + "Live", 0);
                if (known[key] == array.Name + "Live")
                {
                    lean.Wrapped($"  have {array.Name}Entered :=", [$"{known[key]}.after_confined", framed], "");
                    known[key] = array.Name + "Entered";
                }
                entryEqualities.Add(known[key] + ".located");
            }
            foreach (var array in walk.Arrays)
                known[(array.Whole, 0)] = $"({array.Whole}.after_confined {framed})";
        }
        // Entry checks every argument in the caller's memory, a value array by its view; that an object or an
        // array of references forms there is read from its fact in the context.
        var facts = entryEqualities.Concat(spec.ValueArrays.Select(array => array.WholeName + ".valid"))
            .Concat(spec.Parameters.Where(array => array.Shape == ParameterShape.WordArray)
                .SelectMany(array => new[] { array.Name + "Valid", array.Name + "Type" }))
            .Concat(spec.Plan?.Premises.Where(fact => fact.Name.EndsWith("Reference", StringComparison.Ordinal))
                .Select(fact => fact.Name) ?? []).ToList();
        // A frame's entry is checked by `cil_checked_side`, which is given that each argument forms.
        string[] formed = [.. walk.Objects.Where(reached => reached.Holder is null)
                .Select(reached => reached.Name + "Live.formed"),
            .. spec.Arrays.Select(array => walk.ArrayFact(array.Name) + ".formed")];
        var frame = walk.NumericHomes ? new ObjectFrame(entry,
            "[" + string.Join(", ", walk.Plan().Entries) + "]", spec.Method.Body.Variables.Count, formed) : null;
        new ObjectPath(lean, spec, walk.Owns, owned, widen, returns, "  ", known, [], facts, [], frame, entryFields)
            .Write(walk);
    }

    /// <summary>The existing entry binder and caller footprint used by a numeric object's execution path, and
    /// the facts that each object and reference array argument forms in the caller's memory.</summary>
    sealed record ObjectFrame(string Entry, string Footprint, int Locals, string[] Formed);

    /// <summary>One path of an object body's proof from where its walk starts, `indent` deep: `known` names
    /// each fact in the memory after a number of writes, `stored` holds the writes so far, `facts` those not
    /// yet given to a step and `branches` the sides of the splits taken.</summary>
    sealed class ObjectPath(Writer lean, Specification spec, Func<Reached, ViewField, bool> owns,
        HashSet<string> ownedSlots, string widen, Returning? returns, string indent,
        Dictionary<(string Key, int Stores), string> known, List<object> stored, List<string> facts,
        List<string> branches, ObjectFrame? frame = null, Dictionary<string, ViewField>? entryFields = null)
    {
        /// <summary>The memory a step after `stores` writes runs in: before any write, the caller's memory, or the
        /// empty memory of a body over words alone, entered by the activation.</summary>
        string ExecutionMemory(int stores) => stores == 0 && frame is null
            ? (spec.Symbolic ? "initial" : "Memory.empty") + ".enterActivation" : ObjectWalk.Memory(stores);

        // An allocation is the first write, after entry has reserved the activation's identity.
        string AllocationWellFormed => frame is null
            ? "(initial.enterActivation_setup.wellFormed wellFormed)" : "wellFormed";

        int localReads;
        // Instructions run by the last call, the contracts used so far, and whether a later call uses one again.
        int composed;
        HashSet<string> used = [];
        bool counted;
        readonly Dictionary<string, ViewField> fieldEqualities = entryFields ?? [];

        bool PureCall(int level) => stored[level - 1] is StubCall or CallStep { Writes: null };

        bool Private(int level) => stored[level - 1] is ObjectFrameEntry or LocalAccess or
            StubCall or CallStep { Writes: null };

        string Live(Reached reached, int stores) => Carry(reached.Name + "Live", stores, (previous, level) =>
            Private(level) && frame is not null
                ? $"{previous}.after_below below{level} {reached.Name}Live.old frameFacts{level}.confined.grows"
                : $"{previous}.after_confined framed{level}");

        string FieldFact(Reached reached, ViewField field, int stores) =>
            Carry(ObjectWalk.Fact(reached, field), stores, (previous, level) =>
            {
                if (PureCall(level) && frame is null)
                {
                    var equality = ObjectWalk.Fact(reached, field) + "Equal" + level;
                    lean.Wrapped($"{indent}have {equality} :=",
                        [$"({previous}.frame", $"framed{level}", "(by simp)).2"], "");
                    Add(equality);
                    fieldEqualities.Add(equality, field);
                    return $"{previous}.after_confined framed{level} (by simp)";
                }
                if (Private(level))
                {
                    var readable = owns(reached, field) ? previous + ".toReadable" : previous;
                    var equality = ObjectWalk.Fact(reached, field) + "Equal" + level;
                    lean.Wrapped($"{indent}have {equality} :=", ($"({readable}.below below{level} " +
                        $"{reached.Name}Live.old frameFacts{level}.confined.grows).2").Terms(), "");
                    Add(equality);
                    fieldEqualities.Add(equality, field);
                    return $"{previous}.after_below below{level} {reached.Name}Live.old " +
                        $"frameFacts{level}.confined.grows";
                }
                // No object with a located field is an array, so an element store is apart from every field.
                if (stored[level - 1] is Allocation) return $"{previous}.after_confined framed{level} {Nowhere}";
                if (stored[level - 1] is ElementAccess element)
                    return $"{previous}.after_confined framed{level} (ReferenceArray.apart_single (show " +
                        $"{reached.Name}.allocation ≠ {element.Array}.allocation from " +
                        $"{ArrayLive(element.Array, level - 1)}.field_ne {previous}.located rfl))";
                var store = (Access)stored[level - 1];
                if (store.Field != field)
                    return $"{previous}.after_confined framed{level} (apart_of_entries rfl)";
                if (store.Object == reached) return $"held{level}.1";
                // The two objects may be one, so `across` splits on whether the store reached this field.
                return $"({previous}.across {Live(store.Object, level - 1)} framed{level} held{level}).1";
            });

        /// <summary>An array argument's `Live` fact after `stores` writes, which keep every older allocation.
        /// </summary>
        string ArrayLive(string array, int stores) => Carry(array + "Live", stores, (previous, level) =>
            $"{previous}.after_confined framed{level}");

        /// <summary>That an array of values is whole after `stores` writes, which keep every older allocation.
        /// </summary>
        string Whole(HeldArray array, int stores) => Carry(array.Whole, stores, (previous, level) =>
            $"{previous}.after_confined framed{level}");

        /// <summary>What element fact `slot` of `array` holds after `stores` writes: `Holds` when the statement
        /// owns it and `Reads` otherwise. The walk lets no element fact cross a store into another array or at an
        /// index not provably different, nor a call that writes an element.</summary>
        string ElementFact(string array, string slot, int stores) => Carry(slot + "At", stores, (previous, level) =>
            stored[level - 1] switch
            {
                ElementAccess { Slot: var written } when written == slot => $"held{level}",
                ElementAccess => $"{previous}.across_ne framed{level} (by decide)",
                Access store => $"{previous}.after_confined framed{level} (ReferenceArray.apart_single (show " +
                    $"{array}.allocation ≠ {store.Object.Name}.allocation from ({ArrayLive(array, level - 1)}" +
                    $".field_ne {FieldFact(store.Object, store.Field, level - 1)}.located rfl).symm))",
                // An allocation and a call that stores nothing are each confined to no footprint.
                Allocation or StubCall or CallStep { Writes: null } =>
                    $"{previous}.after_confined framed{level} {Nowhere}",
                _ => throw new InvalidOperationException($"no carry of `{slot}` across write {level}")
            });

        /// <summary>That nothing lies in the empty footprint an allocation writes.</summary>
        const string Nowhere = "(fun _ member => nomatch member)";

        /// <summary>That write `level` keeps every allocation: a slot store's equation, a field write's, or the
        /// memory equation of a call that stores nothing, which only enters its activation.</summary>
        string Kept(int level) => stored[level - 1] switch
        {
            Access { Field.Kind: ClassViews.FieldKind.Word } => $"(write_allocations _ _ _ _ _ written{level})",
            StubCall or CallStep { Writes: null } => $"((congrArg Memory.allocations {Entered(stored[level - 1])} :) " +
                $": stored{level}.allocations = {ExecutionMemory(level - 1)}.allocations)",
            _ => $"(ReferenceArray.allocations_of_setSlot wrote{level})"
        };

        /// <summary>The fact that the memory after a call that stores nothing is the memory before it with the
        /// callee's activation entered: the first part of its contract's `post`, as the call's steps name it.
        /// </summary>
        static string Entered(object call) => call switch
        {
            CallStep { Callee.Walk.NumericHomes: true } => throw new InvalidOperationException(
                "a callee that keeps locals states no memory equation"),
            CallStep { Callee: { Open: true, Walk.Returned: null } } open => $"kept{open.Number}",
            CallStep closed => $"post{closed.Number}",
            StubCall stub => $"kept{stub.Number}",
            _ => throw new InvalidOperationException("only a call enters an activation")
        };

        /// <summary>That `found.Holder`'s field holds `found.Target` after `stores` writes, as an equation and as the
        /// facts a step is given: the caller's premise, or the store's equation with the field's equations across
        /// the calls after it, which each store nothing and keep the value.</summary>
        /// <remarks>The step is given the store's own equation, since each later equation rewrites the field's
        /// value back to the memory before its call.</remarks>
        (string Equation, string[] Facts) FoundHeld(FieldTarget found, int stores)
        {
            if (found.Written == 0) return (found.Held, [found.Held]);
            _ = FieldFact(found.Holder, found.Field, stores);
            var equalities = Enumerable.Range(found.Written + 1, stores - found.Written)
                .Select(level => ObjectWalk.Fact(found.Holder, found.Field) + "Equal" + level).ToArray();
            var stored = found.Held + ".2";
            return (equalities.Aggregate(stored, (chain, equality) => $"({equality}.trans {chain})"),
                [.. equalities, stored]);
        }

        /// <summary>`formed`, the formation of a reference in `initial`, after `stores` writes; the walk lets
        /// none cross a call that writes.</summary>
        string FormedAt(string formed, int stores)
        {
            if (formed == "rfl") return formed;
            var key = formed.EndsWith(".formed", StringComparison.Ordinal) ? formed[..^".formed".Length] : formed;
            known.TryAdd((key, 0), formed);
            return Carry(key, stores, (previous, level) => stored[level - 1] is Allocation
                ? $"formObject_of_confined framed{level} {AllocationWellFormed} {previous}"
                : $"(formObject_of_allocations {Kept(level)} _).trans {previous}");
        }

        /// <summary>A store's covariance premise after `stores` writes: an object of the model keeps its class
        /// across any confined write, and any other reference across writes that keep every allocation.</summary>
        string StorableAt(ElementAccess access, int stores)
        {
            known.TryAdd((access.Storable!, 0), access.Storable!);
            return Carry(access.Storable!, stores, (previous, level) => access.Target is { } target
                ? $"ReferenceArray.storableIn_after_confined {previous} framed{level} {Live(target, level - 1)}.old"
                : stored[level - 1] is Allocation
                    ? $"ReferenceArray.storableIn_of_confined {previous} framed{level} " +
                        $"{AllocationWellFormed} {FormedAt(access.Formed!, level - 1)}"
                    : $"(ReferenceArray.storableIn_of_allocations {Kept(level)} _ _).trans {previous}");
        }

        string Carry(string key, int stores, Func<string, int, string> across)
        {
            if (known.TryGetValue((key, stores), out var name)) return name;
            if (stores == 0) throw new InvalidOperationException($"no fact `{key}` in the caller's memory");
            var previous = Carry(key, stores - 1, across);
            var carried = across(previous, stores);
            name = key + stores;
            lean.Wrapped($"{indent}have {name} :=", carried.Terms(), "");
            known[(key, stores)] = name;
            return name;
        }

        /// <summary>Wrap between tactic facts, or between the arguments of a fact wider than a line.</summary>
        void WriteFacts(string head, List<string> steps, string tail)
        {
            var width = Writer.Limit - Writer.ContinuationIndent(head);
            var parts = steps.SelectMany((step, index) =>
            {
                var fact = (index == 0 ? "[" : "") + step + (index + 1 < steps.Count ? "," : "]");
                return fact.Length > width ? fact.Terms() : [fact];
            });
            lean.Wrapped(head, parts, tail);
        }

        void Add(string fact)
        {
            if (!facts.Contains(fact)) facts.Add(fact);
        }

        internal void Write(ObjectWalk walk)
        {
            foreach (var (index, step) in walk.Steps.Index())
            {
                if (step is IContractCall current)
                {
                    used.Add(current.Contract);
                    var seen = used.ToHashSet();
                    counted = ObjectWalk.Flatten(walk.Steps.Skip(index + 1)).OfType<IContractCall>()
                        .Any(later => !seen.Add(later.Contract) && later.OnlyWords);
                }
                if (step is ObjectFrameEntry entered)
                {
                    Enter(entered);
                    continue;
                }
                if (step is LocalAccess local)
                {
                    Local(local);
                    continue;
                }
                if (step is Split split)
                {
                    // Each side keeps the facts introduced before the split and adds its own after it.
                    lean.Line($"{indent}by_cases {split.Fact} : {split.Condition}");
                    foreach (var (where, side, outcome) in new[] { (split.Holds.Where, split.Holds.Walk, "holds"),
                        (split.Fails.Where, split.Fails.Walk, "fails") })
                    {
                        lean.Noted(indent, "·", $"`{split.Fact}` {outcome}: continues at {where}");
                        // A side of a framed body goes on from the homes, loads and field values of the path so far.
                        var path = new ObjectPath(lean, spec, owns, ownedSlots, widen, returns, indent + "  ",
                            new(known), [.. stored], [.. facts, split.Fact], [.. branches, $"`{split.Fact}` {outcome}"],
                            frame) { localReads = localReads, composed = composed, used = [.. used] };
                        foreach (var (equality, field) in fieldEqualities) path.fieldEqualities.Add(equality, field);
                        path.Write(side);
                    }
                    return;
                }
                if (step is Thrown thrown)
                {
                    // Nothing has stepped to the throw, so the facts so far must already contradict.
                    lean.Comment(indent, $"`{spec.Method.Name}` throws at {thrown.Where}" +
                        (branches.Count == 0 ? "" : " where " + string.Join(" and ", branches)) +
                        ", which its precondition must rule out");
                    lean.Line($"{indent}exfalso");
                    lean.Line($"{indent}cil_loop_obligation [{returns!.Contract}]");
                    return;
                }
                if (step is CallStep call)
                {
                    Call(call);
                    continue;
                }
                if (step is StubCall stubbed)
                {
                    Stubbed(stubbed);
                    continue;
                }
                if (step is ElementAccess element)
                {
                    Element(element);
                    continue;
                }
                if (step is Allocation made)
                {
                    Allocate(made, walk.SlotsOf(made.Array));
                    continue;
                }
                if (step is ArrayUse use)
                {
                    if (use.Array.Words is { } array)
                    {
                        Add(WordValid(array, use.Stores));
                        if (use.Length)
                        {
                            Add(array.Name + "Reference");
                            WordLength(array, use.Stores);
                        }
                    }
                    else Add(Whole(use.Array, use.Stores) + ".valid");
                    continue;
                }
                if (step is WordRead read)
                {
                    WordElement(read);
                    continue;
                }
                Access((Access)step);
            }
            Return(walk);
        }

        /// <summary>Enters the extracted frame and fixes the run's actual memory before stepping.</summary>
        void Enter(ObjectFrameEntry entered)
        {
            var homes = Enumerable.Range(0, frame!.Locals).Select(index => $"localHome{index}").ToArray();
            var pattern = homes.Concat(["stored1", "enter"]);
            lean.Wrapped($"{indent}obtain ⟨{string.Join(", ", pattern)}⟩ :=",
                new[] { frame.Entry + ".checked", "initial" }
                    .Concat(spec.Parameters.Select(parameter => parameter.Name))
                    .Concat(["wellFormed"]).Concat(spec.Parameters
                        .Where(parameter => parameter.Shape == ParameterShape.WordArray)
                        .Select(array => array.Name + "Valid")), "");
            lean.Line($"{indent}have setup := enter.setup");
            lean.Line($"{indent}have frameFacts1 := enter.frame {frame.Footprint}");
            lean.Line($"{indent}have below1 := enter.entryMemory.kept");
            Add("setup");
            Add(frame.Entry + ".frame");
            if (returns is null) lean.Line($"{indent}apply WP.exists_execution");
            lean.Line($"{indent}refine WP.enter (by cil_lookup [])");
            WriteFacts($"{indent}  (by cil_checked_side", [.. frame.Formed, .. facts], ") setup ?_");
            stored.Add(entered);
        }

        /// <summary>Loads or updates a numeric home through its existing frame snapshots.</summary>
        void Local(LocalAccess local)
        {
            var current = $"frameFacts{local.Stores}";
            if (!local.Store)
            {
                var name = "localLoaded" + ++localReads;
                lean.Line($"{indent}have {name} := {current}.load {local.Index}");
                Add(name);
                return;
            }
            var next = local.Stores + 1;
            var kind = EnumTypes.Storage(spec.Method.Body.Variables[local.Index].VariableType).FullName is
                "System.Int64" or "System.UInt64" ? "word64" : "word32";
            lean.Wrapped($"{indent}obtain ⟨stored{next}, localWritten{next}, frameFacts{next}, below{next}⟩ :=",
                [$"{current}.store {local.Index} ({ScalarConstructor(local.Width)} {local.Value})",
                    $"(kind := .{kind})"], "");
            lean.Line($"{indent}  rfl");
            Add($"localWritten{next}");
            stored.Add(local);
        }

        /// <summary>An array view remains valid across confined writes, calls and allocation.</summary>
        string WordValid(Parameter array, int stores) => Carry(array.Name + "Valid", stores, (_, level) =>
            $"{array.Name}.validate_preserved {array.Name}Valid wellFormed {ArrayAllocations(level)}");

        /// <summary>Every caller allocation remains present after the writes on this path.</summary>
        string ArrayAllocations(int stores)
        {
            if (frame is not null && stores > 0)
                return $"(show AllocationExtension initial stored{stores} from " +
                    $"⟨frameFacts{stores}.confined.grows, frameFacts{stores}.confined.allocations⟩)";
            known.TryAdd(("arrayAllocations", 0), frame is null
                ? "(show AllocationExtension initial initial.enterActivation from " +
                  "⟨(Confined.enterActivation [] initial).grows, (Confined.enterActivation [] initial).allocations⟩)"
                : "(AllocationExtension.refl initial)");
            return Carry("arrayAllocations", stores, (previous, level) =>
                $"{previous}.trans (show AllocationExtension {ExecutionMemory(level - 1)} stored{level} " +
                $"from ⟨framed{level}.grows, framed{level}.allocations⟩)");
        }

        /// <summary>A non-null array's length, without changing the array view's binding.</summary>
        void WordLength(Parameter array, int stores)
        {
            var name = array.Name + "LengthStep" + stores;
            var memory = ExecutionMemory(stores);
            lean.Line($"{indent}have {name} : ∀ body pc args frame rest,");
            lean.Line($"{indent}    step body .ldlen pc args frame (.array {array.Name} :: rest)");
            lean.Line($"{indent}      {memory} = .ok (.next (pc + 1)");
            lean.Line($"{indent}        (.scalar (.i64 (BitVec.ofNat 64 {array.Name}.length)) :: rest) frame");
            lean.Line($"{indent}        {memory}) := by");
            lean.Line($"{indent}  intros");
            lean.Line($"{indent}  simp [step_ldlen_array_eq, {WordValid(array, stores)}, " +
                $"{array.Name}Reference, checkedAt, Except.mapError] <;> rfl");
            Add(name);
        }

        /// <summary>A scalar read from contents preserved by disjoint confined effects or slot writes.</summary>
        void WordElement(WordRead read)
        {
            var array = read.Array;
            if (!read.CallerIndex)
            {
                lean.Wrapped($"{indent}have {read.Name}Bound :", [read.Index, "<", array.ElementsName + ".length"],
                    ":= by");
                lean.Noted(indent + "  ", "sorry", "the index in the current memory is within the supplied array");
            }
            known.TryAdd((array.Name + "Contents", 0),
                array.Name + (frame is null ? "Contents.enterActivation" : "Contents"));
            var contents = Carry(array.Name + "Contents", read.Stores, (previous, level) =>
            {
                if (Private(level) && frame is not null)
                    return $"{previous}.after_below_valid {array.Name}Valid wellFormed below{level}";
                if (PureCall(level) || stored[level - 1] is Access { Called: true } or
                    Access { Field.Kind: ClassViews.FieldKind.Word } or Allocation)
                {
                    var apart = stored[level - 1] is Access write
                        ? $"(by simpa only [SpanApart, {previous}.elementWidth, {previous}.length, " +
                            $"List.mem_singleton, forall_eq] using " +
                            $"{read.Writes.First(item => item.Write == write).Apart})"
                        : "(by intro _ _ _ member; nomatch member)";
                    return $"{previous}.after_confined_valid {array.Name}Valid wellFormed " +
                        $"{ArrayAllocations(level - 1)}.next framed{level} {apart}";
                }
                return $"(show SpanContents stored{level} {array.Name}.storage {array.Width} {array.ElementsName} " +
                    $"from wrote{level} ▸ {previous}.after_setSlot _ _)";
            });
            lean.Wrapped($"{indent}obtain ⟨{read.Name}Reference, {read.Name}Found, {read.Name}Loaded⟩ :=",
                $"{contents}.array_load {WordValid(array, read.Stores)} (by decide) {read.Name}Bound".Terms(), "");
            Add($"{read.Load.LoadLemma} (index := .i32 _) rfl {read.Name}Found {read.Name}Loaded");
        }

        /// <summary>A `newarr` charged to the budget premise, confined to no caller memory, with a `Holds` of null
        /// for each element the body touches; the array and memory it makes are generalized, the array with the
        /// equation `Identity` that dates it after every caller allocation.</summary>
        void Allocate(Allocation made, (string Slot, string Index)[] slots)
        {
            var number = made.Stores + 1;
            var array = made.Array;
            var memory = ExecutionMemory(made.Stores);
            var formed = AllocationWellFormed;
            var created = $"(objectMemory {memory} (referenceArrayType {made.Element}) " +
                $"(CIL.objectFieldSlot * {made.Length}))";
            string Fresh(string index) =>
                $"ReferenceArray.fresh {memory} {made.Element} (length := {made.Length}) (index := {index}) " +
                "(by decide) (by decide)";
            lean.Wrapped($"{indent}have {array}Allocated :=", ($"newReferenceArray_ok {formed} {made.Element} " +
                $"(value := .i32 {made.Length}) (length := {made.Length}) (Or.inl rfl) (by decide) (by decide) " +
                $"{array}Budget").Terms(), "");
            lean.Wrapped($"{indent}have {array}Created :=",
                $"allocateObject_ok {formed} (referenceArrayType {made.Element}) {array}Budget (by decide)".Terms(),
                "");
            lean.Wrapped($"{indent}have framed{number} :",
                ($"Confined [] {memory} {created} := Confined.ofMemoryBelow " +
                $"(allocateObject_effect {array}Created).memoryBelow (Nat.le_refl _) (by simp [objectMemory])").Terms(), "");
            foreach (var (slot, index) in slots) lean.Wrapped($"{indent}have {slot} :=", Fresh(index).Terms(), "");
            var live = $"{array}Live{number}";
            lean.Wrapped($"{indent}have {live} :=", $"({Fresh("0")}).1.toLive".Terms(), "");
            var facts = string.Join(" ", slots.Select(slot => slot.Slot).Append(live));
            lean.Wrapped($"{indent}generalize", $"{created} = stored{number}".Terms(),
                $"at {array}Allocated framed{number} {facts}");
            lean.Wrapped($"{indent}generalize {array}Identity :", [$"(⟨{memory}.nextIdentity, 0⟩ : Reference)", "=",
                array], $"at {array}Allocated {facts}");
            foreach (var (slot, _) in slots) known[(slot + "At", number)] = slot;
            known[(array + "Live", number)] = live;
            Add(array + "Allocated");
            Add(made.Element);
            stored.Add(made);
        }

        /// <summary>An array argument's length or element access, with its facts carried across the writes
        /// before it.</summary>
        void Element(ElementAccess access)
        {
            var slot = access.Slot!;
            var level = access.Stores;
            // The array argument is pushed again in the memory the access runs in, where its carried fact
            // must be in the context for the steps to read that it forms and where its length lies.
            _ = ArrayLive(access.Array, level);
            if (access.Kind == ElementKind.Length) return;
            // What the access pushes or stores must form in the memory it runs in.
            var formed = access switch
            {
                { Target: { } target } => Live(target, level) + ".formed",
                { Value: ".null" } => "rfl",
                _ => FormedAt(access.Formed!, level)
            };
            if (access.Kind == ElementKind.Load)
            {
                if (level == 0)
                {
                    Add($"({slot}.facts_forms {slot}Forms).1");
                    Add($"({slot}.facts_forms {slot}Forms).2");
                }
                else
                {
                    var fact = ElementFact(access.Array, slot, level);
                    var reads = ownedSlots.Contains(slot) ? fact + ".reads" : fact;
                    Add($"({reads}.facts {formed}).1");
                    Add($"({reads}.facts {formed}).2");
                }
                if (access.Target is null) Add(formed);
                return;
            }
            var number = level + 1;
            var owned = level == 0 ? slot : ElementFact(access.Array, slot, level) + ".1";
            var obtained = access switch
            {
                { Target: not null } => $"{owned}.store {Live(access.Target, level)} {StorableAt(access, level)}",
                { Value: ".null" } => $"{owned}.store_null",
                _ => $"{owned}.store_formed {formed} {StorableAt(access, level)}"
            };
            lean.Wrapped($"{indent}obtain ⟨located{number}, checked{number}, written{number}, framed{number}, " +
                $"held{number}⟩ :=", [obtained], "");
            lean.Wrapped($"{indent}generalize wrote{number} :",
                [$"setSlot {ExecutionMemory(level)}", $"(ReferenceArray.slot {access.Array} {access.Index})",
                    access.Value!, $"= stored{number}"], $"at written{number} framed{number} held{number}");
            if (access.Value != ".null" && access.Target is null) Add(formed);
            Add($"located{number}");
            Add($"checked{number}");
            Add($"written{number}");
            stored.Add(access);
        }

        void Call(CallStep call)
        {
            foreach (var reached in call.Live)
            {
                Add(Live(reached, call.Stores));
            }
            foreach (var need in call.Needs)
            {
                // A callee that only reads a field asks `Readable` of it, even where the caller owns it.
                var fact = FieldFact(need.Object, need.Field, call.Stores);
                Add(need.Kind == AccessKind.Read && owns(need.Object, need.Field) ? fact + ".toReadable" : fact);
            }
            foreach (var fact in call.Found.SelectMany(found => FoundHeld(found, call.Stores).Facts)) Add(fact);
            if (call.Callee.Open)
            {
                // The facts the callee's body needs come in the order its contract's `pre` states them.
                var given = new List<string>();
                if (call.Callee.Walk.NumericHomes) given.Add($"frameFacts{call.Stores}.wellFormed");
                foreach (var reached in call.Callee.Walk.Objects)
                {
                    var passed = call.Passed.First(pair => pair.Callee == reached).Passed;
                    given.Add(Live(passed, call.Stores));
                    foreach (var field in reached.Fields.Where(field => call.Callee.Walk.Accesses.Any(access =>
                        access.Object == reached && access.Field == field)))
                    {
                        var held = passed.Fields.First(candidate => candidate.Lean == field.Lean);
                        var fact = FieldFact(passed, held, call.Stores);
                        given.Add(owns(passed, held) && !call.Callee.Walk.Owns(reached, field)
                            ? fact + ".toReadable" : fact);
                    }
                }
                if (given.Count != call.Callee.Plan.Premises.Count + (call.Callee.Walk.NumericHomes ? 1 : 0))
                    throw new InvalidOperationException($"`{call.Callee.Name}Contract.pre` states facts the call " +
                        "does not give");
                Permit(call.Callee.Name, call.Number, call.Input!, ExecutionMemory(call.Stores), call.Where!,
                    given);
            }
            Add($"{call.Callee.Name}_holds");
            Add($"{call.Callee.Name}Contract");
            if (frame is null) Add("leaveFrame");
            else Add($"frameFacts{call.Stores}.wellFormed");
            var number = call.Number;
            // Each call returns a memory with a fresh activation identity.
            StepThrough(call);
            if (frame is null) facts.Clear();
            Add(call.Callee.Name + "Contract");
            // A conditional store gives the caller a postcondition with two cases, not a single field value.
            if (call.Writes is { } writes && call.Callee.Effect is null)
            {
                var index = writes.Stores + 1;
                lean.Line($"{indent}have framed{index} := call{number}.framed");
                lean.Line($"{indent}have held{index} := call{number}.post");
                if (frame is not null) lean.Line($"{indent}have invoked{number} := call{number}.invoked");
                lean.Line($"{indent}dsimp only [{call.Callee.Name}Contract] at framed{index} held{index}");
                if (frame is not null) CarryCallFrame(call, index);
                RewriteCallFields(call, $"held{index}");
                if (call.Callee.Walk.Returned is not null)
                {
                    lean.Line($"{indent}obtain ⟨held{index}, returned{number}⟩ := held{index}");
                    lean.Line($"{indent}subst output{number}");
                }
                stored.Add(writes);
                return;
            }
            if (call.Callee.Walk.NumericHomes)
            {
                var index = call.Stores + 1;
                lean.Line($"{indent}have framed{index} := call{number}.framed");
                lean.Line($"{indent}have post{number} := call{number}.post");
                lean.Line($"{indent}have invoked{number} := call{number}.invoked");
                lean.Line($"{indent}dsimp only [{call.Callee.Name}Contract] at framed{index} post{number}");
                CarryCallFrame(call, index);
                lean.Wrapped($"{indent}have below{index} :=", [$"framed{index}.nil_memoryBelow.weaken",
                    $"frameFacts{call.Stores}.confined.grows"], "");
                RewriteCallFields(call, $"post{number}");
                if (call.Callee.Walk.Returned is not null)
                {
                    lean.Line($"{indent}subst output{number}");
                }
                stored.Add(call);
                return;
            }
            lean.Line($"{indent}have post{number} := call{number}.post");
            lean.Line($"{indent}dsimp only [{call.Callee.Name}Contract] at post{number}");
            // Keep the callee's postcondition intact when its effects depend on a test.
            if (call.Callee.Walk.Returned is not null && call.Found.Length > 0)
            {
                // The result is stated of whatever objects the fields hold: those the caller's facts name.
                lean.Line($"{indent}obtain ⟨post{number}, returned{number}⟩ := post{number}");
                lean.Wrapped($"{indent}have returned{number} := returned{number}",
                    call.Found.SelectMany(found => new[] { found.Target.Name, FoundHeld(found, call.Stores).Equation }),
                    "");
                lean.Line($"{indent}subst returned{number}");
            }
            else if (call.Callee.Walk.Returned is not null)
                lean.Line($"{indent}obtain ⟨post{number}, rfl⟩ := post{number}");
            else if (call.Callee is { Open: true, Effect: null })
                lean.Line($"{indent}obtain ⟨kept{number}, post{number}⟩ := post{number}");
            KeepCall(call, call.Stores, number, call.Callee.Name);
        }

        /// <summary>States a contract's `pre` at a call before the steps that reach it, from the `given` facts
        /// its body needs, and leaves what its author adds as a hole.</summary>
        void Permit(string name, int number, string input, string memory, string where, List<string> given)
        {
            lean.Wrapped($"{indent}have permitted{number} :", $"{name}Contract.pre {input} {memory}".Terms(), ":= by");
            if (given.Count > 0)
                lean.Wrapped($"{indent}  refine", [.. given.Select((fact, position) =>
                    (position == 0 ? "⟨" : "") + fact + ","), "?_⟩"], "");
            lean.Noted(indent + "  ", "sorry", $"`{name}Contract.pre` at the call at {where}, from `assumed`");
            Add($"permitted{number}");
        }

        /// <summary>A call through a stub's contract: its precondition is a hole stated before the steps that
        /// reach the call, and its postcondition is all the path learns of the result.</summary>
        void Stubbed(StubCall call)
        {
            var name = call.Stub.Name;
            var number = call.Number;
            Permit(name, number, call.Input, ExecutionMemory(call.Stores), call.Where, []);
            Add($"{name}_holds");
            Add($"{name}Contract");
            if (frame is null) Add("leaveFrame");
            else Add($"frameFacts{call.Stores}.wellFormed");
            StepThrough(call);
            // A frame's entry and homes are stepped again from the start, so its facts stay.
            if (frame is null) facts.Clear();
            Add($"{name}Contract");
            lean.Line($"{indent}have post{number} := call{number}.post");
            lean.Line($"{indent}dsimp only [{name}Contract] at post{number}");
            // The contract's memory equation stays `kept`, which carries allocation facts across the call.
            lean.Line($"{indent}obtain ⟨kept{number}, post{number}⟩ := post{number}");
            KeepCall(call, call.Stores, number, name);
        }

        /// <summary>Steps through a call and names its final memory, output and result. Loading an object for a later
        /// call needs facts of the memory this one leaves, which ends the steps. Words need none, so the steps would
        /// also take a later call of the same contract, and a count ends them instead. Uncounted steps end somewhere
        /// past their call, so every call before a counted one is counted too.</summary>
        void StepThrough(IContractCall call)
        {
            var (memory, output, result) =
                ($"stored{call.Stores + 1}", $"output{call.Number}", $"call{call.Number}");
            // The steps may push these in the memory the call starts in, which they read from the context to form.
            foreach (var waiting in call.Waiting) _ = Live(waiting, call.Stores);
            if (counted)
            {
                WriteFacts($"{indent}cil_contract_steps {call.Executed - composed}", facts, "");
                lean.Line($"{indent}clear lastCall");
                lean.Line($"{indent}rename Memory => {memory}");
                lean.Line($"{indent}rename {call.Result} => {output}");
                lean.Line($"{indent}rename CallResult .. => {result}");
            }
            else
            {
                WriteFacts($"{indent}cil_contract_steps", facts, "");
                lean.Line($"{indent}  with {memory} {output} {result}");
            }
            composed = call.Executed;
        }

        void KeepCall(object call, int previous, int number, string contract)
        {
            var index = previous + 1;
            lean.Line($"{indent}have framed{index} := call{number}.framed");
            lean.Line($"{indent}dsimp only [{contract}Contract] at framed{index}");
            if (frame is not null)
            {
                lean.Line($"{indent}obtain ⟨fuel{number}, invoked{number}⟩ := call{number}.invoked");
                lean.Wrapped($"{indent}have callFormed{number} := invoke_preserves_wellFormed",
                    ["_ _ _ _ _ _ _", $"frameFacts{previous}.wellFormed", $"invoked{number}"], "");
                lean.Wrapped($"{indent}have frameFacts{index} := frameFacts{previous}.after_confined",
                    [$"framed{index}", $"callFormed{number}", "(by simp)", "(by simp)"], "");
                lean.Wrapped($"{indent}have below{index} := framed{index}.nil_memoryBelow.weaken",
                    [$"frameFacts{previous}.confined.grows"], "");
            }
            stored.Add(call);
        }

        /// <summary>Rewrites a callee's returned values from actual entry memory to frozen field values.</summary>
        void RewriteCallFields(CallStep call, string post)
        {
            var terms = call.Callee.Walk.Returned + " " + call.Callee.Store?.Value;
            var equalities = fieldEqualities.Where(pair => terms.Contains(pair.Value.Lean + ".of ",
                StringComparison.Ordinal)).Select(pair => pair.Key).Reverse();
            foreach (var equality in equalities) lean.Line($"{indent}try rw [{equality}] at {post}");
        }

        /// <summary>A call preserves local homes when its footprint lies in the caller's older storage.</summary>
        void CarryCallFrame(CallStep call, int index)
        {
            var number = call.Number;
            lean.Line($"{indent}obtain ⟨fuel{number}, invoked{number}⟩ := invoked{number}");
            lean.Wrapped($"{indent}have callFormed{number} := invoke_preserves_wellFormed",
                ["_ _ _ _ _ _ _", $"frameFacts{call.Stores}.wellFormed", $"invoked{number}"], "");
            lean.Wrapped($"{indent}have frameFacts{index} := frameFacts{call.Stores}.after_confined",
                [$"framed{index}", $"callFormed{number}"], "");
            if (call.Writes is { } writes)
            {
                lean.Line($"{indent}  (by intro entry member; simp only [List.mem_singleton] at member");
                lean.Line($"{indent}      subst entry; exact ⟨_, by simp, Within.refl _⟩)");
                lean.Line($"{indent}  (by intro entry member; simp only [List.mem_singleton] at member");
                lean.Line($"{indent}      subst entry; exact {writes.Object.Name}Live.old)");
            }
            else lean.Line($"{indent}  (by simp) (by simp)");
        }

        void Access(Access access)
        {
            var fact = FieldFact(access.Object, access.Field, access.Stores);
            if (access.Opaque)
            {
                // The load pushes the reference as it is, so later tests and stores need it to form.
                var forms = fact + "Forms";
                Add($"{fact}.load_forms {forms}");
                Add(forms + ".formed");
                return;
            }
            if (access.Kind == AccessKind.Load)
            {
                // An element of positive width lets the load find the array's length from its size. The load
                // of an unsigned word field is read from the field's fact in the context.
                if (access.Field.Kind == ClassViews.FieldKind.Reference)
                    Add($"{fact}.facts {access.Target!.Held} {access.Target.Name}Live");
                else if (access.Field.Kind == ClassViews.FieldKind.Array)
                    Add($"{fact}.facts {access.Array!.Held} {Whole(access.Array, access.Stores)} (by decide)");
                else if (access.Signed) Add(fact + ".signedFacts");
                return;
            }
            var stores = access.Stores + 1;
            if (access.Field.Kind == ClassViews.FieldKind.Array)
            {
                lean.Wrapped($"{indent}obtain ⟨written{stores}, framed{stores}, held{stores}⟩ :=",
                    $"{fact}.store_whole {Whole(access.Array!, access.Stores)}".Terms(), "");
                lean.Wrapped($"{indent}generalize wrote{stores} :", [$"setSlot {ExecutionMemory(access.Stores)}",
                    $"({access.Field.Lean}.address {access.Object.Name})", access.Value!, $"= stored{stores}"],
                    $"at written{stores} framed{stores} held{stores}");
                if (access.Array!.Words is { } words)
                {
                    lean.Wrapped($"{indent}have writtenArray{stores} :",
                        ($"storeArraySlot {ExecutionMemory(access.Stores)} ({access.Field.Lean}.address " +
                        $"{access.Object.Name}) {words.Name} {words.ArrayElement} = .ok stored{stores} := by")
                        .Terms(), "");
                    lean.Line($"{indent}  simpa only [← {words.Name}Type, ← {words.Name}Reference] " +
                        $"using written{stores}");
                    Add($"writtenArray{stores}");
                }
            }
            else if (access.Field.Kind == ClassViews.FieldKind.Reference)
            {
                var target = access.Target is { } reached ? Live(reached, access.Stores) : null;
                var value = access.Target is { } named ? $"(.address {named.Name})" : access.Value!;
                var formed = access.Formed is null ? null : FormedAt(access.Formed, access.Stores);
                lean.Line($"{indent}obtain ⟨written{stores}, framed{stores}, held{stores}⟩ := " + (target is null
                    ? $"{fact}.store_formed {(formed == "rfl" ? $"(value := {value}) rfl" : formed)}"
                    : $"{fact}.store {target}"));
                if (target is null && formed != "rfl" &&
                    facts.Any(f => f.EndsWith("Entered.2", StringComparison.Ordinal)))
                {
                    var equalities = facts.Where(f => f.EndsWith("Entered.2", StringComparison.Ordinal));
                    foreach (var equality in equalities)
                        lean.Line($"{indent}try rw [{equality}] at written{stores} framed{stores} held{stores}");
                }
                lean.Wrapped($"{indent}generalize wrote{stores} :", [$"setSlot {ExecutionMemory(access.Stores)}",
                    $"({access.Field.Lean}.address {access.Object.Name})", value, $"= stored{stores}"],
                    $"at written{stores} framed{stores} held{stores}");
                // The store checks the stored reference is formed in the memory it writes.
                if (target is null && formed != "rfl") Add(formed!);
            }
            else
            {
                lean.Wrapped($"{indent}obtain ⟨stored{stores}, written{stores}, framed{stores}, held{stores}⟩ :=",
                    [$"{fact}.store {access.Value}"], "");
                // The stack can hold a field read after a call, which these equate with the value `written` names.
                foreach (var (equality, read) in fieldEqualities)
                    if (access.Value!.Contains(read.Lean + ".of ", StringComparison.Ordinal)) Add(equality);
            }
            // The object's fact is carried to this memory, where the steps read that it forms.
            _ = Live(access.Object, access.Stores);
            Add($"written{stores}");
            if (frame is not null)
            {
                lean.Wrapped($"{indent}have frameFacts{stores} := frameFacts{access.Stores}.write written{stores}",
                    [$"⟨{access.Field.Lean}.entry {access.Object.Name}, by simp,",
                        "by simp [WordField.entry, numberBytes_length, Within]⟩"], "");
                lean.Line($"{indent}  {access.Object.Name}Live.old");
            }
            stored.Add(access);
        }

        void Return(ObjectWalk walk)
        {
            var widened = Enumerable.Range(1, stored.Count)
                .Where(index => !Private(index) || frame is null && PureCall(index))
                .Select(index => $"(framed{index}.widen (by {widen}))")
                .ToArray();
            var confined = widened.Aggregate("(Confined.enterActivation _ initial)",
                (chain, next) => $"({chain}.trans {next})");
            if (frame is not null)
            {
                lean.Line($"{indent}have exited := frameFacts{stored.Count}.leave setup");
                confined = "exited.1";
                for (var index = 1; index <= stored.Count; index++)
                {
                    if (stored[index - 1] is not Access access) continue;
                    var carriedHeld = $"held{index}";
                    for (var later = index + 1; later <= stored.Count; later++)
                    {
                        if (Private(later))
                            carriedHeld = $"({carriedHeld}.after_below below{later} {access.Object.Name}Live.old " +
                                $"frameFacts{later}.confined.grows)";
                        else if (stored[later - 1] is Access other && other.Field != access.Field)
                            carriedHeld = $"({carriedHeld}.after_confined framed{later} (apart_of_entries rfl))";
                        else { carriedHeld = ""; break; }
                    }
                    if (carriedHeld.Length == 0) continue;
                    lean.Wrapped($"{indent}have held{index}Final :=", ($"{carriedHeld}.after_below exited.2 " +
                        $"{access.Object.Name}Live.old exited.1.grows").Terms(), "");
                }
            }
            // Elements of a fresh array are no caller memory: the footprint forgets them.
            if (stored.OfType<Allocation>().FirstOrDefault() is { } made)
            {
                var indices = stored.OfType<ElementAccess>().Where(access => access.Array == made.Array)
                    .Select(access => access.Index!).Distinct().ToArray();
                if (indices.Length > 0)
                    confined = $"(Confined.forget_fresh (fresh := [{string.Join(", ", indices)}].map " +
                        $"(ReferenceArray.entry {made.Array})) {confined} " +
                        $"(fun entry member => Nat.le_trans (Nat.le_succ _) " +
                        $"(ReferenceArray.entries_young {made.Array}Identity _ entry member)))";
            }
            // A chain that forgets fresh entries is too long for one line, so it wraps between its terms.
            string[] Parts(string tail) => (confined + tail).Terms();
            // A returned object must still form in the memory the last store left, as its carried fact says.
            if (walk.Objects.FirstOrDefault(reached => $"(.address {reached.Name})" == walk.Returned) is { } result)
                _ = Live(result, stored.Count);
            // The return leaves the method's frame, which owns no caller memory.
            // After a call the steps may already have reached the return.
            if (frame is null) Add("leaveFrame");
            WriteFacts(walk.Steps.LastOrDefault() is CallStep or StubCall
                ? $"{indent}try cil_contract_steps" : $"{indent}cil_contract_steps", facts, "");
            var where = branches.Count == 0 ? "" : " where " + string.Join(" and ", branches);
            if (returns is not null)
            {
                if (widened.Length == 0 && frame is null) confined = $"({confined})";
                lean.Wrapped(returns.Post.Contains("?_", StringComparison.Ordinal) ? $"{indent}refine"
                    : $"{indent}exact", ContractEvidence.Returned(returns, Parts("")), "");
                if (!returns.Open) return;
                // The open `post` is still a projection of the contract, so the hole shows what its author wrote.
                lean.Line($"{indent}dsimp only");
                if (returns.Effect is { } effect)
                {
                    var proof = stored.Count == 0 ? "rfl" : effect.Evidence;
                    var equation = effect.WhenTrue == (stored.Count != 0) ? "ite_eq_left" : "ite_eq_right";
                    lean.Line($"{indent}rw [{equation} {effect.Test.Fact}]");
                    lean.Line($"{indent}refine ⟨{proof}, ?_⟩");
                }
                else if (returns.Kept) lean.Line($"{indent}refine ⟨rfl, ?_⟩");
                lean.Noted(indent, "sorry", ContractEvidence.PostHole(returns.Contract, where));
                return;
            }
            var boolean = spec.Result is { Boolean: true };
            lean.Wrapped(spec.Result is null ? $"{indent}refine ⟨rfl,"
                : boolean ? $"{indent}refine ⟨?result, ?encoded," : $"{indent}refine ⟨_, rfl,",
                spec.Framed ? Parts(",") : [], "?_⟩");
            if (boolean)
            {
                // The returned word is computed, not named, so the author chooses the Bool it encodes.
                lean.Noted(indent, "case result => sorry", "the Bool the returned word encodes");
                lean.Noted(indent, "case encoded => sorry", "the returned word is that Bool's encoding");
            }
            // An allocation and a conditional effect leave no unconditional `held` fact.
            var stores = Enumerable.Range(1, stored.Count)
                .Where(index => stored[index - 1] is not (Allocation or CallStep) && !Private(index))
                .ToArray();
            var held = string.Join(", ", stores.Select(index => $"`held{index}`"));
            var stubbed = walk.Stubbed.ToList();
            var posts = string.Join(", ", stubbed.Select(number => $"`post{number}`"));
            lean.Noted(indent, "sorry", "Postcondition of the returned value" + where +
                (stores.Length == 0 ? "" : $", with {held} the stored fields") +
                (stubbed.Count == 0 ? ""
                    : stubbed.Count == 1 ? $", from `assumed` and {posts}, the helper's `post` of `output{stubbed[0]}`"
                    : $", from `assumed` and {posts}, each helper's `post` of its result"));
        }
    }
}
