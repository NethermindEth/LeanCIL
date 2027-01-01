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

        /// <summary>The CoreLib definitions <c>ConstructorImage.of?</c> places for this overload alone.</summary>
        internal int Definitions => Raised switch
        {
            ExceptionType.ArgumentOutOfRange => 7,
            ExceptionType.BaseException => 4,
            _ => 6
        };
    }

    /// <summary>A caller's construction links and the binding its evidence states.</summary>
    internal sealed record BoundCaller(IReadOnlyList<(int Pc, string Link)> Links, GenericEvidence.Binding Evidence);

    /// <summary>
    /// The links of <paramref name="method"/>'s bound constructions to the image's head definition, the first slot
    /// after the <paramref name="locals"/> local methods: an allocation, or a direct call for a base constructor.
    /// </summary>
    internal static BoundCaller Binding(MethodDefinition method, IReadOnlySet<Instruction> sites, int locals)
    {
        var code = method.Body.Instructions;
        var pcs = Enumerable.Range(0, code.Count).Where(pc => sites.Contains(code[pc])).ToArray();
        var links = pcs.Select(pc =>
        {
            if (code[pc].OpCode.Code == Code.Call) return (pc, $".direct {locals}");
            var constructor = ((MethodReference)code[pc].Operand).Resolve() ??
                throw new InvalidDataException($"Unresolved bound constructor: {code[pc].Operand}");
            var (bases, size) = Allocation(constructor.DeclaringType);
            return (pc, $".object {locals} {LeanText.ClassList(bases)} {size} []");
        }).ToArray();
        return new(links, new(locals, pcs));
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

    /// <summary>The image of a package's overload, with the recursion depth its binding and rows need.</summary>
    internal static void EmitImage(StringBuilder lean, Package package) =>
        lean.AppendLine($$"""
            set_option maxRecDepth 65536
            /-- The CoreLib definitions, getter declarations and dependency slices of the bound constructions. -/
            def constructorImage : Runtime.Net11WinX64.ConstructorImage :=
              (Runtime.Net11WinX64.ConstructorImage.of? [{{package.Overload.Lean}}]).get (by cil_kernel_rfl)
            """);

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

    /// <summary>The literal-message sites a package binds, by method, all of one overload.</summary>
    internal sealed class Package(Overload overload,
        IReadOnlyDictionary<MethodDefinition, IReadOnlySet<Instruction>> sites)
    {
        internal Overload Overload { get; } = overload;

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
    /// The sites bound to one constructor image, or null when none bind. Every bound caller carries the
    /// dependency slices of one overload, so sites of a second overload keep their fold, as do all sites of a method
    /// whose metadata also names a type of a second overload. A base <c>Exception(string)</c> call has no fold, so its
    /// overload is the one bound whenever a method makes one, whatever the method order.
    /// </summary>
    internal static Package? Bind(MethodDefinition[] methods, FeatureProfile profile, int imports)
    {
        if (imports != 0) return null;
        var bound = methods.Select(method => (Method: method, Sites: Sites(method, profile)))
            .Where(entry => entry.Sites.Count != 0).ToArray();
        if (bound.Length == 0) return null;
        var first = bound.SelectMany(entry => entry.Method.Body.Instructions
                .Where(site => entry.Sites.Contains(site) && BaseMessageCall(entry.Method, site))
                .Select(site => (entry.Method, Site: site)))
            .Concat(bound.Select(entry =>
                (entry.Method, Site: entry.Method.Body.Instructions.First(entry.Sites.Contains))))
            .First();
        var overload = OverloadOf(first.Method, first.Site)!.Value;
        // Rechecked for the selected overload alone, whose slices define no other overload's types.
        var sites = methods.Select(method => (Method: method, Sites: Sites(method, profile, overload)))
            .Where(entry => entry.Sites.Count != 0).ToDictionary(entry => entry.Method, entry => entry.Sites);
        return sites.Count == 0 ? null : new(overload, sites);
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
    /// The live constructions of <paramref name="only"/>, or of any bound overload, in <paramref name="method"/> whose
    /// literal loads run on every entry, when every System.Runtime type the method's metadata names is the owner or a
    /// parameter type of one of those constructions, or the string handler of an interpolation fold that the
    /// <c>ArgumentException(string)</c> image carries. A base <c>Exception(string)</c> call of a pinned exception
    /// class's constructor is one.
    /// </summary>
    internal static IReadOnlySet<Instruction> Sites(MethodDefinition method, FeatureProfile profile,
        Overload? only = null)
    {
        if (!method.HasBody || method.HasGenericParameters || method.DeclaringType.HasGenericParameters ||
            profile.Architecture == "arm64" || profile.NativeWidth != 64 || !profile.LittleEndian) return Empty;
        HashSet<Instruction> sites = [];
        HashSet<Instruction>? branchTargets = null;
        foreach (var site in method.Body.Instructions)
            if (OverloadOf(method, site) is { } overload && (only is null || overload == only) &&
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
    /// interpolation fold, which only the <see cref="ArgumentMessage"/> slices define.
    /// </summary>
    static bool RuntimeTypesCovered(MethodDefinition method, IReadOnlySet<Instruction> sites)
    {
        var systemObject = method.Module.TypeSystem.Object.Resolve();
        var baseCall = sites.Any(site => site.OpCode.Code == Code.Call);
        if (BaseMetadataReferences(method).Any(type =>
                !(baseCall && ObjectTypes.IsExceptionRoot(type)) && type.Resolve() != systemObject))
            return false;
        var interpolated = sites.Any(site => OverloadOf(method, site) == ArgumentMessage)
            ? Interpolations.Analyze(method).Folded : null;
        return !NonBoundMetadataReferences(method, sites, interpolated).Any();
    }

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
    /// The System.Runtime class/value-type references named outside the bound constructor operands. When the image
    /// carries the string handler, <paramref name="interpolated"/> holds the folded instructions whose handler calls
    /// Lean rebinds, and admission confines every handler local to them.
    /// </summary>
    static IEnumerable<TypeReference> NonBoundMetadataReferences(MethodDefinition method,
        IReadOnlySet<Instruction> sites, IReadOnlySet<Instruction>? interpolated)
    {
        List<TypeReference> types = [method.ReturnType,
            .. method.Parameters.Select(parameter => parameter.ParameterType),
            .. method.Body.Variables.Select(variable => variable.VariableType)
                .Where(type => interpolated is null || !Interpolations.IsHandler(type))];
        foreach (var handler in method.Body.ExceptionHandlers)
            if (handler.CatchType is { } catchType) types.Add(catchType);
        foreach (var instruction in method.Body.Instructions)
        {
            if (sites.Contains(instruction) || interpolated?.Contains(instruction) == true) continue;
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
        return RuntimeNamed(types);
    }

    static IEnumerable<TypeReference> Named(TypeReference type) => type switch
    {
        GenericInstanceType generic => Named(generic.ElementType).Concat(generic.GenericArguments.SelectMany(Named)),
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
