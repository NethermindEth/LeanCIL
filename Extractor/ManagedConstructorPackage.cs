using System.Text;
using Mono.Cecil;
using Mono.Cecil.Cil;

namespace Nethermind.LeanCIL;

/// <summary>
/// The literal-message exception constructions and the base <c>Exception(string)</c> calls of pinned exception
/// classes, bound to their CoreLib constructors, and the Lean that binds them: a single-method package for a caller
/// whose only call is a construction, and otherwise rebound callers with the CoreLib rows appended after the local
/// methods.
/// </summary>
internal static class ManagedConstructorPackage
{
    /// <summary>The parameter lists of the bound overloads, by the Lean <c>TypeExpr</c> each parameter has.</summary>
    internal enum Shape { Message, MessageMessage, MessageActualMessage, MessageMessageInner, MessageInner }

    /// <summary>
    /// A bound overload, named by exception owner and parameter list as <c>ConstructorImage.of?</c> takes it.
    /// </summary>
    internal readonly record struct Overload(ExceptionType Raised, Shape Shape)
    {
        /// <summary>The Lean selector of this overload.</summary>
        internal string Lean => $"(.{Raised.LeanName()}, [{string.Join(", ", Parameters)}])";

        string[] Parameters => Shape switch
        {
            Shape.Message => [Message],
            Shape.MessageMessage => [Message, Message],
            Shape.MessageActualMessage => [Message, "Extraction.actualParameter", Message],
            Shape.MessageMessageInner => [Message, Message, Inner],
            Shape.MessageInner => [Message, Inner],
            _ => throw new ArgumentOutOfRangeException(nameof(Shape))
        };

        const string Message = "Extraction.messageParameter";
        const string Inner = "Extraction.innerParameter";

        /// <summary>
        /// The CoreLib definitions <c>ConstructorImage.of?</c> places for this overload alone, in order and by the name
        /// of the Lean namespace that holds each. The overload's own constructor is the first.
        /// </summary>
        internal string[] Definitions => this switch
        {
            { Raised: ExceptionType.ArgumentOutOfRange, Shape: Shape.MessageMessage } =>
                ["RangeCtor", "ArgumentCtor", .. MessageBases],
            { Raised: ExceptionType.ArgumentOutOfRange } => ["ActualValueCtor", "ArgumentCtor", .. MessageBases],
            { Raised: ExceptionType.Argument, Shape: Shape.Message } => ["ArgumentMessageCtor", .. MessageBases],
            { Raised: ExceptionType.Argument, Shape: Shape.MessageMessage } => ["ArgumentCtor", .. MessageBases],
            { Raised: ExceptionType.Argument } => ["ArgumentInnerCtor", .. InnerBases],
            { Raised: ExceptionType.InvalidOperation, Shape: Shape.Message } =>
                ["InvalidOperationMessageCtor", .. MessageBases],
            { Raised: ExceptionType.InvalidOperation } => ["InvalidOperationInnerCtor", .. InnerBases],
            { Raised: ExceptionType.BaseException } => MessageBases[1..],
            _ => throw new InvalidOperationException($"No constructor definitions for {Raised}.")
        };
    }

    // Outside Overload: a static field gives a type a static constructor, and extraction refuses its methods.
    static readonly string[] Roots = ["ExceptionCtor", "ObjectCtor", "SetHResult"];
    static readonly string[] MessageBases = ["SystemExceptionCtor", "ExceptionMessageCtor", .. Roots];
    static readonly string[] InnerBases = ["SystemInnerCtor", "ExceptionInnerCtor", .. Roots];

    /// <summary>
    /// A caller's construction links, the program slots of the constructors they name, and the binding its evidence
    /// states.
    /// </summary>
    internal sealed record BoundCaller(IReadOnlyList<(int Pc, string Link)> Links, IReadOnlySet<int> Constructors,
        GenericEvidence.Binding Evidence);

    /// <summary>
    /// The links of the constructions <paramref name="package"/> binds in <paramref name="method"/>, or null for a
    /// method without one. Each link names its overload's constructor among the image's definitions, which follow
    /// the <paramref name="locals"/> local methods: an allocation, or a direct call for a base constructor.
    /// </summary>
    internal static BoundCaller? Binding(MethodDefinition method, Package package, int locals)
    {
        if (package.Of(method) is not { } sites) return null;
        var code = method.Body.Instructions;
        var pcs = Enumerable.Range(0, code.Count).Where(pc => sites.Contains(code[pc])).ToArray();
        SortedSet<int> constructors = [];
        var links = pcs.Select(pc =>
        {
            var slot = locals + package.Position(OverloadOf(method, code[pc])!.Value);
            constructors.Add(slot);
            if (code[pc].OpCode.Code == Code.Call) return (pc, $".direct {slot}");
            var constructor = ((MethodReference)code[pc].Operand).Resolve() ??
                throw new InvalidDataException($"Unresolved bound constructor: {code[pc].Operand}");
            var (bases, size) = Allocation(constructor.DeclaringType);
            return (pc, $".object {slot} {LeanText.ClassList(bases)} {size} []");
        }).ToArray();
        return new(links, constructors, new(locals, pcs));
    }

    /// <summary>
    /// The CoreLib bases of a bound exception class, nearest first and without System.Object, and its size at one
    /// slot per instance field. Its bound constructor rows, not the extractor's class admission, run its
    /// initialisation.
    /// </summary>
    static (string[] Bases, int Size) Allocation(TypeDefinition type)
    {
        List<TypeDefinition> chain = [];
        for (var current = type; current is not null && current.BaseType is not null;
             current = current.BaseType.Resolve())
            chain.Add(current);
        var fields = chain.Sum(owner => owner.Fields.Count(field => !field.IsStatic));
        return ([.. chain.Skip(1).Select(GenericEvidence.ObjectType)], ObjectTypes.FieldSlot * fields);
    }

    /// <summary>
    /// The heartbeat limit of a command that evaluates a caller's binding, whose cost grows with the caller's body. It
    /// applies to that command alone, so the declarations after a failed binding end at the default limit.
    /// </summary>
    internal const string BindingLimit = "set_option maxHeartbeats 30000000 in";

    /// <summary>The image of a package's overloads, with the recursion depth its binding and rows need.</summary>
    internal static void EmitImage(StringBuilder lean, Package package)
    {
        var overloads = string.Join(", ", package.Overloads.Select(overload => overload.Lean));
        lean.AppendLine($$"""
            set_option maxRecDepth 65536
            /-- The CoreLib definitions and getter declarations of the bound constructions. -/
            def constructorImage : Runtime.Net11WinX64.ConstructorImage :=
              (Runtime.Net11WinX64.ConstructorImage.of? [{{overloads}}]).get (by cil_kernel_rfl)
            """);
    }

    /// <summary>
    /// The image's rows after the local methods, checked with the pins of the first bound caller. The decoder inputs
    /// receive the local methods, which the appended rows' call table reads.
    /// </summary>
    internal static void EmitRows(StringBuilder lean, string locals, int caller, StringBuilder? decoderInputs)
    {
        var table = $$"""
            /-- The local methods in program order, the first slots of the call table. -/
            def localMethods : List Extraction.SpecializedMethod := [{{locals}}]
            """;
        lean.Append(table).Append('\n');
        decoderInputs?.AppendLine(table);
        lean.AppendLine($$"""
            /-- The image's CoreLib definitions after the local methods, and its getter declarations. -/
            cil_evaluated runtimeRows : List (Extraction.MethodEvidence × Method) × List Extraction.MethodEvidence :=
              constructorImage.rows? localMethods method{{caller}}Body profile environment
            def managedDeclarations : List Extraction.MethodEvidence := runtimeRows.2
            """);
    }

    /// <summary>
    /// The appended CoreLib methods as literals with their instruction equations, the rows they equal and the check
    /// of those rows against the callable table. The decoder inputs receive each method's definition.
    /// </summary>
    internal static void EmitRuntimeMethods(StringBuilder lean, int locals, int count, StringBuilder? decoderInputs)
    {
        var names = Enumerable.Range(locals, count).Select(n => $"method{n}").ToArray();
        lean.AppendLine("""
            theorem runtime_validated : runtimeRows.1.all (Extraction.ManagedPackage.rowValid environment assemblies
                platformDefinitions callableMethods) = true := by cil_kernel_rfl
            """);
        for (var index = 0; index < count; index++)
        {
            var decoded = $"cil_decoded_method {names[index]} := " +
                $"constructorImage.rowMethod? localMethods profile environment {index}";
            decoderInputs?.AppendLine(decoded);
            lean.AppendLine($"""
                {decoded} from_rows runtimeRows_eq runtime_validated
                cil_instruction_equations {names[index]}
                cil_resolution_facts {names[index]}
                """);
        }
        lean.AppendLine($$"""
            theorem runtime_methods : runtimeRows.1.map Prod.snd = [{{string.Join(", ", names)}}] := by cil_kernel_rfl
            """);
    }

    /// <summary>The sites a package binds, by method, and the overloads they construct, each once.</summary>
    internal sealed class Package(Overload[] overloads,
        IReadOnlyDictionary<MethodDefinition, IReadOnlySet<Instruction>> sites)
    {
        internal IReadOnlyList<Overload> Overloads { get; } = overloads;

        /// <summary>The image's CoreLib definitions. One that several overloads reach has its first position.</summary>
        readonly string[] definitions = [.. overloads.SelectMany(overload => overload.Definitions).Distinct()];

        internal int DefinitionCount => definitions.Length;

        /// <summary>The position of <paramref name="overload"/>'s constructor among the image's definitions.</summary>
        internal int Position(Overload overload) => Array.IndexOf(definitions, overload.Definitions[0]);

        /// <summary>The bound sites of <paramref name="method"/>, or null for a method without one.</summary>
        internal IReadOnlySet<Instruction>? Of(MethodDefinition method) => sites.GetValueOrDefault(method);
    }

    /// <summary>The construction of a single-method extraction with no imports, or null.</summary>
    internal static Instruction? Site(MethodDefinition[] methods, FeatureProfile profile, int imports) =>
        methods.Length == 1 && imports == 0 ? Site(methods[0], profile) : null;

    /// <summary>
    /// The construction of a single-method package: the bound <c>newobj</c> that is the method's only call.
    /// </summary>
    internal static Instruction? Site(MethodDefinition entry, FeatureProfile profile)
    {
        if (!entry.HasBody) return null;
        var calls = entry.Body.Instructions.Where(site => site.OpCode.FlowControl == FlowControl.Call)
            .Take(2).ToArray();
        return calls is [{ OpCode.Code: Code.Newobj } site] && Sites(entry, profile).Contains(site) ? site : null;
    }

    /// <summary>
    /// The sites bound to one constructor image, or null when none bind. The image holds every overload those sites
    /// construct, in method and code order, and each bound caller carries the dependency slices of its own overloads.
    /// </summary>
    internal static Package? Bind(MethodDefinition[] methods, FeatureProfile profile, int imports)
    {
        if (imports != 0) return null;
        var sites = methods.Select(method => (Method: method, Sites: Sites(method, profile)))
            .Where(entry => entry.Sites.Count != 0).ToArray();
        if (sites.Length == 0) return null;
        var overloads = sites.SelectMany(entry => entry.Method.Body.Instructions.Where(entry.Sites.Contains)
            .Select(site => OverloadOf(entry.Method, site)!.Value)).Distinct().ToArray();
        return new(overloads, sites.ToDictionary(entry => entry.Method, entry => entry.Sites));
    }

    /// <summary>The bound constructions of each method of an extraction, single-method or packaged.</summary>
    internal static Func<MethodDefinition, IReadOnlySet<Instruction>?> Bound(MethodDefinition[] methods,
        FeatureProfile profile, int imports)
    {
        if (Site(methods, profile, imports) is { } site) return _ => new HashSet<Instruction> { site };
        var package = Bind(methods, profile, imports);
        return method => package?.Of(method);
    }

    /// <summary>
    /// The live constructions of any bound overload in <paramref name="method"/> whose literal loads run on every
    /// entry, when every System.Runtime type the method's metadata names is the owner or a parameter type of one of
    /// those constructions, the owner of a null guard, or the string handler of an interpolation fold that the
    /// <c>ArgumentException(string)</c> slices carry. A base <c>Exception(string)</c> call of a pinned exception
    /// class's constructor is one.
    /// </summary>
    internal static IReadOnlySet<Instruction> Sites(MethodDefinition method, FeatureProfile profile)
    {
        if (!method.HasBody || method.HasGenericParameters || method.DeclaringType.HasGenericParameters ||
            profile.Architecture == "arm64" || profile.NativeWidth != 64 || !profile.LittleEndian) return Empty;
        HashSet<Instruction> sites = [];
        HashSet<Instruction>? branchTargets = null;
        foreach (var site in method.Body.Instructions)
            if (OverloadOf(method, site) is { } overload &&
                LoadsOnEveryEntry(branchTargets ??= BranchTargets(method.Body), site, Loads(overload)))
                sites.Add(site);
        return sites.Count != 0 && RuntimeTypesCovered(method, sites) ? sites : Empty;
    }

    static readonly IReadOnlySet<Instruction> Empty = new HashSet<Instruction>();

    /// <summary>The overload whose dependency slices also define the interpolated string handler.</summary>
    static readonly Overload ArgumentMessage = new(ExceptionType.Argument, Shape.Message);

    static Overload? OverloadOf(MethodDefinition method, Instruction site) => site switch
    {
        { OpCode.Code: Code.Newobj, Operand: MethodReference constructor } => OverloadOf(constructor),
        { OpCode.Code: Code.Call } when BaseMessageCall(method, site) =>
            new Overload(ExceptionType.BaseException, Shape.Message),
        _ => null
    };

    /// <summary>
    /// A call in a constructor of a pinned class whose base is System.Exception to that base's <c>.ctor(string)</c>.
    /// </summary>
    static bool BaseMessageCall(MethodDefinition method, Instruction site) =>
        method is { IsConstructor: true, IsStatic: false, DeclaringType.BaseType: { } parent } &&
        ObjectTypes.IsExceptionRoot(parent) &&
        site.Operand is MethodReference { Name: ".ctor", HasThis: true, ExplicitThis: false } ctor &&
        ctor is not GenericInstanceMethod && ctor.DeclaringType.MetadataToken == parent.MetadataToken &&
        ctor.DeclaringType.Module == parent.Module && ctor.ReturnType.MetadataType == MetadataType.Void &&
        ctor.Parameters is [{ ParameterType: { MetadataType: MetadataType.String } message }] &&
        RuntimeModels.ExactScope(message, PlatformAssemblies.SystemRuntime);

    static Overload? OverloadOf(MethodReference ctor)
    {
        if (ctor.Name != ".ctor" || !ctor.HasThis || ctor is GenericInstanceMethod ||
            ctor.Parameters.Any(parameter => LayoutEvidence.Scope(parameter.ParameterType) != TypeTests.RuntimeScope))
            return null;
        var parameters = ctor.Parameters.Select(parameter => parameter.ParameterType.MetadataType).ToArray();
        var innerException = ctor.Parameters is [.., { ParameterType.FullName: "System.Exception" }];
        Shape? shape = (Throws.Owner(ctor.DeclaringType), parameters) switch
        {
            (ExceptionType.ArgumentOutOfRange, [MetadataType.String, MetadataType.String]) => Shape.MessageMessage,
            (ExceptionType.ArgumentOutOfRange, [MetadataType.String, MetadataType.Object, MetadataType.String]) =>
                Shape.MessageActualMessage,
            (ExceptionType.Argument, [MetadataType.String]) => Shape.Message,
            (ExceptionType.Argument, [MetadataType.String, MetadataType.String]) => Shape.MessageMessage,
            (ExceptionType.Argument, [MetadataType.String, MetadataType.String, MetadataType.Class])
                when innerException => Shape.MessageMessageInner,
            (ExceptionType.InvalidOperation, [MetadataType.String]) => Shape.Message,
            (ExceptionType.InvalidOperation, [MetadataType.String, MetadataType.Class])
                when innerException => Shape.MessageInner,
            _ => null
        };
        return shape is { } bound ? new(Throws.Owner(ctor.DeclaringType)!.Value, bound) : null;
    }

    // The loads directly before newobj that make the message a literal, so no resource getter runs. The
    // ArgumentException and Exception(string) constructors read no resource, so their message may be any string.
    static Code[] Loads(Overload overload) => overload switch
    {
        { Raised: ExceptionType.Argument or ExceptionType.BaseException } => [],
        { Shape: Shape.MessageInner } => [Code.Ldstr, Code.Ldnull],
        _ => [Code.Ldstr]
    };

    /// <summary>
    /// Whether every System.Runtime class/value-type reference in <paramref name="method"/> outside the bound
    /// constructor sites is System.Object on the declaring type chain, or the System.Exception base whose
    /// constructor a bound site calls: a bound caller attaches the carried System.Runtime facade slice and rewrites
    /// only the bound constructor operands, so any other System.Runtime TypeRef (such as a catch type or field type)
    /// would resolve to CoreLib and mismatch its unrewritten operand. Lean also rewrites the handler calls of an
    /// interpolation fold, which only the <see cref="ArgumentMessage"/> slices define, and resolves each
    /// <c>ThrowIfNull</c> guard to the CoreLib definition that the facade forwards to. The same two bases are the only
    /// System.Runtime bases that a pinned type named elsewhere may have, and no operand may name a primitive.
    /// </summary>
    static bool RuntimeTypesCovered(MethodDefinition method, IReadOnlySet<Instruction> sites)
    {
        var systemObject = method.Module.TypeSystem.Object.Resolve();
        var baseCall = sites.Any(site => site.OpCode.Code == Code.Call);
        bool Defined(TypeReference type) =>
            baseCall && ObjectTypes.IsExceptionRoot(type) || type.Resolve() == systemObject;

        if (!BaseMetadataReferences(method).All(Defined)) return false;
        var interpolated = sites.Any(site => OverloadOf(method, site) == ArgumentMessage)
            ? Interpolations.Analyze(method).Folded : null;
        var unbound = UnboundInstructions(method, sites, interpolated).ToArray();
        if (unbound.Any(NamesPrimitive)) return false;
        var named = NonBoundMetadataReferences(method, unbound, interpolated).SelectMany(Named).ToArray();
        return !RuntimeNamed(named).Any() && RuntimeNamed(PinnedBases(method.Module, named)).All(Defined);
    }

    // Lean reads a pinned type's storage kind from its immediate base alone, so a base further up needs no definition.
    static IEnumerable<TypeReference> PinnedBases(ModuleDefinition module, IEnumerable<TypeReference> types) =>
        types.Where(type => PinnedAssemblies.Declares(type, module)).Select(type => type.Resolve()?.BaseType)
            .OfType<TypeReference>();

    // A signature encodes a primitive as an element type. An operand or a member's owner names it by a System.Runtime
    // TypeRef, which the slices do not forward; they forward System.Object but define none of its members.
    static bool NamesPrimitive(Instruction instruction) =>
        (instruction.Operand as TypeReference ?? (instruction.Operand as MemberReference)?.DeclaringType) is { } type &&
        type is not (TypeDefinition or TypeSpecification or GenericParameter) &&
        type.MetadataType is not (MetadataType.Class or MetadataType.ValueType) &&
        LayoutEvidence.Scope(type) == TypeTests.RuntimeScope;

    static IEnumerable<TypeReference> RuntimeNamed(IEnumerable<TypeReference> types) =>
        types.SelectMany(Named).Where(type => type is not TypeDefinition &&
            type.MetadataType is MetadataType.Class or MetadataType.ValueType &&
            LayoutEvidence.Scope(type) == TypeTests.RuntimeScope);

    static IEnumerable<TypeReference> BaseMetadataReferences(MethodDefinition method)
    {
        List<TypeReference> types = [];
        for (var owner = method.DeclaringType; owner is not null; owner = owner.DeclaringType)
            if (owner.BaseType is { } baseType) types.Add(baseType);
        for (var owner = method.DeclaringType.BaseType?.Resolve(); owner?.Module == method.Module;
             owner = owner.BaseType?.Resolve())
            if (owner.BaseType is { } baseType) types.Add(baseType);
        return RuntimeNamed(types);
    }

    /// <summary>
    /// The instructions outside the bound constructor sites and the null guards, whose forwarder and definition
    /// every bound caller can carry. When the image carries the string handler, <paramref name="interpolated"/> holds
    /// the folded instructions whose handler calls Lean rebinds.
    /// </summary>
    static IEnumerable<Instruction> UnboundInstructions(MethodDefinition method, IReadOnlySet<Instruction> sites,
        IReadOnlySet<Instruction>? interpolated) =>
        method.Body.Instructions.Where(instruction =>
            !sites.Contains(instruction) && interpolated?.Contains(instruction) != true &&
            !(instruction.Operand is MethodReference guard && ArgumentGuards.IsNullGuard(guard)));

    /// <summary>
    /// The types that the signature, locals, catch clauses and <paramref name="unbound"/> instructions name. Admission
    /// confines every handler local to the <paramref name="interpolated"/> instructions.
    /// </summary>
    static IEnumerable<TypeReference> NonBoundMetadataReferences(MethodDefinition method,
        IEnumerable<Instruction> unbound, IReadOnlySet<Instruction>? interpolated)
    {
        List<TypeReference> types = [method.ReturnType,
            .. method.Parameters.Select(parameter => parameter.ParameterType),
            .. method.Body.Variables.Select(variable => variable.VariableType)
                .Where(type => interpolated is null || !Interpolations.IsHandler(type))];
        foreach (var handler in method.Body.ExceptionHandlers)
            if (handler.CatchType is { } catchType) types.Add(catchType);
        foreach (var instruction in unbound)
        {
            switch (instruction.Operand)
            {
                case MethodReference reference:
                    types.Add(reference.DeclaringType);
                    types.Add(reference.ReturnType);
                    types.AddRange(reference.Parameters.Select(parameter => parameter.ParameterType));
                    if (reference is GenericInstanceMethod generic) types.AddRange(generic.GenericArguments);
                    break;
                case FieldReference reference:
                    types.Add(reference.DeclaringType);
                    types.Add(reference.FieldType);
                    break;
                case TypeReference reference:
                    types.Add(reference);
                    break;
                case CallSite callSite:
                    types.Add(callSite.ReturnType);
                    types.AddRange(callSite.Parameters.Select(parameter => parameter.ParameterType));
                    break;
            }
        }
        return types;
    }

    static IEnumerable<TypeReference> Named(TypeReference type) => type switch
    {
        GenericInstanceType generic => Named(generic.ElementType).Concat(generic.GenericArguments.SelectMany(Named)),
        FunctionPointerType pointer => ManagedPointers.SignatureTypes(pointer).SelectMany(Named),
        TypeSpecification specification => Named(specification.ElementType),
        GenericParameter => [],
        _ => [type]
    };
    /// <summary>The branch and switch targets shared by every candidate in one method.</summary>
    static HashSet<Instruction> BranchTargets(MethodBody body) =>
        body.Instructions.SelectMany(instruction => instruction.Operand switch
        {
            Instruction target => [target],
            Instruction[] targets => targets,
            _ => Array.Empty<Instruction>()
        }).ToHashSet();

    /// <summary>
    /// The instructions before <paramref name="site"/> are <paramref name="loads"/> in order, and no branch
    /// enters after the first load, so every path to the allocation runs them all.
    /// </summary>
    static bool LoadsOnEveryEntry(IReadOnlySet<Instruction> entered, Instruction site, Code[] loads)
    {
        var current = site;
        for (var index = loads.Length - 1; index >= 0; index--)
        {
            if (entered.Contains(current)) return false;
            current = current.Previous;
            if (current?.OpCode.Code != loads[index]) return false;
        }
        return !entered.Contains(site);
    }

    internal static void EmitSource(StringBuilder lean, int assembly) =>
        lean.AppendLine($$"""
            /-- The physical source fields for binding a managed constructor entry. -/
            def constructorSource : Runtime.Net11WinX64.ConstructorSource := {
              original := method0Original, body := method0Body, arguments := method0TypeArgumentsRaw,
              reachable := method0Reachable, featureStates := method0FeatureStates,
              layoutUses := method0LayoutUses, dispatchTypes := method0DispatchTypes,
              assembly := assembly{{assembly}}, signature := method0Signature }
            /-- The executable definitions and managed declarations derived from this caller. -/
            def managedPackage : Option Extraction.ManagedPackage :=
              Runtime.Net11WinX64.constructorPackage? constructorSource imports profile environment
            """);

    internal static void Emit(StringBuilder lean, int assembly)
    {
        EmitSource(lean, assembly);
        lean.AppendLine($$"""
            set_option maxRecDepth 65536
            {{BindingLimit}}
            /-- Binding must succeed to publish this extraction. -/
            cil_evaluated boundPackage : Extraction.ManagedPackage := managedPackage
            def assemblies := Runtime.Net11WinX64.packagePins sourceAssemblies
            def methodEvidence := boundPackage.rows.map Prod.fst
            def managedDeclarations := boundPackage.declarations
            def specializedMethods := Extraction.specializationTable
              (Extraction.callableEvidence methodEvidence managedDeclarations)
            def program : Program := boundPackage.methods
            @[cil_code] def method0 : Method := boundPackage.root.2
            def signatures : List String := methodEvidence.map Extraction.MethodEvidence.signature
            theorem signatures_length : signatures.length = program.length := by cil_kernel_rfl
            def importSignatures : List String := []
            theorem importSignatures_length : importSignatures.length = imports.length := rfl
            theorem translation_valid : Extraction.TranslationValid rawLayouts computedLayouts
                assemblies platformDefinitions methodEvidence imports program managedDeclarations :=
              Extraction.ManagedPackage.translationValid (package := boundPackage) (environment := environment)
                (pins := assemblies) (platform := platformDefinitions) (by cil_kernel_rfl)
            #print axioms translation_valid
            """);
    }
}
