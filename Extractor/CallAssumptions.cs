using System.Text;
using System.Text.Json;
using Mono.Cecil;

namespace Nethermind.LeanCIL;

/// <summary>Caller-selected summaries and effect interpretations of external members.</summary>
internal sealed class CallAssumptions
{
    internal const string ContractOption = "--assume-interface-contract";
    internal const string EffectOption = "--assume-interface-effect";
    internal const string SourceOption = "--assume-interface-source";

    /// <summary>A selected member can have a summary, an effect interpretation, or both.</summary>
    internal sealed record Selection(string Member, string? ContractConstant, bool Effect,
        bool InterfaceDispatch);

    /// <summary>The common resolved binding used by import slots and effect declarations.</summary>
    internal sealed record Binding(string Identity, string Member, string? ContractConstant,
        int ParameterCount, bool ReturnsValue, bool HasThis, bool Effect, int? ImportSlot,
        MethodReference Reference)
    {
        internal Descriptor Describe(int precedingSlots) =>
            new(ImportSlot is { } slot ? precedingSlots + slot : null, Identity, Member,
                ContractConstant, ContractConstant is null ? "effect" : "method",
                ParameterCount, ReturnsValue, HasThis, Effect);
    }

    /// <summary>The shared binding record in extraction and verification provenance.</summary>
    internal sealed record Descriptor(int? Slot, string Identity, string Member,
        string? ContractConstant, string ContractKind, int ParameterCount, bool ReturnsValue,
        bool HasThis, bool Effect);

    /// <summary>A hashed selection input, distinct from a contract or a runtime guarantee.</summary>
    internal sealed record EffectInput(string Path, string Sha256);

    internal sealed record ContractInput(string Member, string ContractConstant);
    internal sealed record ModuleInput(string Module, string Path, string Sha256);
    internal sealed record Inputs(ContractInput[] Contracts, string[] InterfaceEffects, ModuleInput[] Sources);

    sealed record Requested(string Selector, string? Scope, string? Assembly,
        MethodSelector.Parsed Parsed, bool InterfaceDispatch, string? Contract, bool Effect);
    sealed record EffectCall(string Assembly, string Signature, string? Kind = null);
    sealed record EffectManifest(int Schema, EffectCall[] Calls, string[] OpaqueTypes);

    static readonly JsonSerializerOptions Json = new(ContractInterface.Json)
    {
        AllowDuplicateProperties = false,
        RespectNullableAnnotations = true,
        RespectRequiredConstructorParameters = true
    };

    [ThreadStatic]
    static CallAssumptions? active;

    readonly SortedDictionary<string, Requested> requested = new(StringComparer.Ordinal);
    readonly Dictionary<(AssemblyName Assembly, string Type, string Method), List<Requested>> byMember = [];
    readonly Dictionary<string, HashSet<AssemblyName>> declaringTypes = new(StringComparer.Ordinal);
    readonly HashSet<string> interfaceTypes = new(StringComparer.Ordinal);
    readonly HashSet<string> opaqueRoots = new(StringComparer.Ordinal);

    /// <summary>The selected summary constants, in deterministic selector order.</summary>
    internal IReadOnlyDictionary<string, string> Contracts =>
        new SortedDictionary<string, string>(requested.Values.Where(item => item.Contract is not null)
            .ToDictionary(item => item.Selector, item => item.Contract!), StringComparer.Ordinal);

    /// <summary>Explicit interface-effect options; file-selected effects retain their input pin.</summary>
    internal IReadOnlyList<string> InterfaceEffects =>
        [.. requested.Values.Where(item => item.Effect && item.Assembly is null)
            .Select(item => item.Selector)];

    /// <summary>The declaring Lean modules shared by the selected assumptions.</summary>
    internal SortedDictionary<string, string> Sources { get; } = new(StringComparer.Ordinal);

    internal EffectInput? Effects { get; private set; }

    /// <summary>Whether this scope explicitly enables effect-only operand forms.</summary>
    internal static bool HasEffects => active?.requested.Values.Any(item => item.Effect) == true;

    /// <summary>Bind the selections to this extraction's exact assembly references.</summary>
    internal IDisposable Activate(PinnedAssemblies pins)
    {
        BindScopes(pins);
        var previous = active;
        active = this;
        return new Scope(() => active = previous);
    }

    /// <summary>A library's own admission cannot inherit its caller's selected models or opaque types.</summary>
    internal static IDisposable WithoutCallerAssumptions()
    {
        var previous = active;
        active = null;
        return new Scope(() => active = previous);
    }

    sealed class Scope(Action restore) : IDisposable
    {
        public void Dispose() => restore();
    }

    /// <summary>Opaque interface receivers preserve the existing parameter-only admission.</summary>
    internal static bool Opaque(TypeReference type) => active?.Receives(type) == true;

    /// <summary>Only the explicitly selected runtime Object root gains ordinary value admission.</summary>
    internal static bool OpaqueRoot(TypeReference type) =>
        type.MetadataType == MetadataType.Object && type is not TypeSpecification &&
        active?.opaqueRoots.Contains(type.FullName) == true &&
        RuntimeModels.ExactScope(type, PlatformAssemblies.SystemRuntime);

    void BindScopes(PinnedAssemblies pins)
    {
        byMember.Clear();
        foreach (HashSet<AssemblyName> scopes in declaringTypes.Values) scopes.Clear();
        if (requested.Count == 0) return;
        var references = pins.Modules.SelectMany(module =>
                module.GetTypeReferences().Concat(module.GetTypes()))
            .Where(type => type.Scope is AssemblyNameReference or ModuleDefinition &&
                declaringTypes.ContainsKey(type.FullName))
            .ToLookup(type => type.FullName, type => (
                Name: AssemblyName.OfScope(type, pins.IdentityMetadata(type.Module)),
                Full: type.Scope is AssemblyNameReference scope
                    ? scope.FullName : type.Module.Assembly.Name.FullName,
                External: type.Scope is AssemblyNameReference));
        foreach (Requested item in requested.Values)
        {
            var candidates = references[item.Parsed.Type]
                .Where(reference => reference.Name is not null &&
                    (!item.InterfaceDispatch || reference.External) &&
                    (item.Assembly is null || item.Assembly == reference.Full) &&
                    (item.Scope is null || reference.Name.ScopeText() == item.Scope))
                .Select(reference => reference.Name!).Distinct().ToArray();
            if (candidates.Length == 0)
                throw new InvalidDataException("No assembly reference matches the assumed call: " + item.Selector);
            if (candidates.Length > 1)
                throw new InvalidDataException("Ambiguous assumed call assembly: " + item.Selector +
                    "; qualify the member with [name,version] or [name,version,culture,publicKeyToken].");
            var assembly = candidates[0];
            declaringTypes[item.Parsed.Type].Add(assembly);
            var key = (assembly, item.Parsed.Type, item.Parsed.Method);
            if (!byMember.TryGetValue(key, out var selectors)) byMember.Add(key, selectors = []);
            selectors.Add(item);
        }
    }

    AssemblyName? DeclaringAssembly(TypeReference type)
    {
        if (type is TypeSpecification || type.Scope is not (AssemblyNameReference or ModuleDefinition) ||
            !declaringTypes.TryGetValue(type.FullName, out var assemblies) ||
            PinnedAssemblies.Active is not { } pins) return null;
        var scope = AssemblyName.OfScope(type, pins.IdentityMetadata(type.Module));
        return scope is not null && assemblies.Contains(scope) ? scope : null;
    }

    internal static bool Names(string option) => option is ContractOption or EffectOption or SourceOption;

    /// <summary>Record a summary, effect selection, or shared Lean source without resolving a body.</summary>
    internal void Add(string option, string value, string? directory = null)
    {
        if (option == EffectOption)
        {
            if (string.IsNullOrWhiteSpace(value) || value.StartsWith("--", StringComparison.Ordinal))
                throw new ArgumentException(EffectOption + " requires Type::Member(parameters).");
            AddMember(value.Trim(), contract: null, effect: true);
            return;
        }
        int separator = option == ContractOption ? value.LastIndexOf('=') : value.IndexOf('=');
        if (string.IsNullOrWhiteSpace(value) || value.StartsWith("--", StringComparison.Ordinal) || separator < 1 ||
            separator == value.Length - 1)
            throw new ArgumentException(option == ContractOption
                ? option + " requires Type::Member(parameters)=Module.contract."
                : option + " requires Module.Name=path.lean.");
        string key = value[..separator].Trim();
        string named = value[(separator + 1)..].Trim();
        if (option == ContractOption)
        {
            if (!ContractInterface.Constant(named))
                throw new ArgumentException("Invalid assumed interface contract constant: " + named);
            AddMember(key, named, effect: false);
            return;
        }
        if (!ContractInterface.ModuleName(key))
            throw new ArgumentException("Invalid assumed call module name: " + key);
        if (Sources.Keys.Any(existing => string.Equals(existing, key, StringComparison.OrdinalIgnoreCase)))
            throw new ArgumentException("Duplicate assumed call module: " + key);
        Sources.Add(key, Path.GetFullPath(named, directory ?? Directory.GetCurrentDirectory()));
    }

    void AddMember(string selector, string? contract, bool effect)
    {
        int end = selector.StartsWith('[') ? selector.IndexOf(']') : -1;
        if (selector.StartsWith('[') && end < 2)
            throw new ArgumentException("Invalid assumed call assembly scope: " + selector);
        var parsed = MethodSelector.Parse(selector[(end + 1)..]);
        if (requested.TryGetValue(selector, out Requested? previous))
        {
            if (contract is not null && previous.Contract is not null || effect && previous.Effect)
                throw new ArgumentException("Duplicate assumed call selection: " + selector);
            requested[selector] = previous with { Contract = contract ?? previous.Contract,
                Effect = previous.Effect || effect };
        }
        else requested.Add(selector,
            new(selector, end < 0 ? null : selector[..(end + 1)], null, parsed, true, contract, effect));
        declaringTypes.TryAdd(parsed.Type, []);
        interfaceTypes.Add(parsed.Type);
    }

    /// <summary>Load effect selections into the same selector and binding machinery as summaries.</summary>
    internal void AddEffects(string path)
    {
        if (Effects is not null) throw new ArgumentException("Duplicate external-effects input.");
        path = Path.GetFullPath(path);
        byte[] bytes = File.ReadAllBytes(path);
        var manifest = JsonSerializer.Deserialize<EffectManifest>(bytes, Json)
            ?? throw new InvalidDataException("Missing external-effects selections.");
        if (manifest.Schema != 1 || manifest.Calls is not { Length: > 0 and <= 100 } ||
            manifest.OpaqueTypes is null || manifest.Calls.Any(call => call is null ||
                string.IsNullOrWhiteSpace(call.Assembly) || string.IsNullOrWhiteSpace(call.Signature) ||
                call.Kind is not (null or "static" or "interface")) ||
            manifest.Calls.Distinct().Count() != manifest.Calls.Length ||
            manifest.OpaqueTypes.Distinct(StringComparer.Ordinal).Count() != manifest.OpaqueTypes.Length ||
            manifest.OpaqueTypes.Any(type => type != "System.Object"))
            throw new InvalidDataException(
                "External effects require unique scoped calls and supported opaque identities.");
        foreach (EffectCall call in manifest.Calls)
        {
            _ = AssemblyNameReference.Parse(call.Assembly);
            string selector = "[" + call.Assembly + "]" + call.Signature;
            var parsed = MethodSelector.Parse(call.Signature);
            if (parsed.Return is null)
                throw new InvalidDataException("An external effect requires a full signature including its return type.");
            if (!requested.TryAdd(selector, new(selector, null, call.Assembly, parsed,
                    call.Kind == "interface", null, true)))
                throw new InvalidDataException("Duplicate assumed effect: " + selector);
            declaringTypes.TryAdd(parsed.Type, []);
            if (call.Kind == "interface") interfaceTypes.Add(parsed.Type);
        }
        opaqueRoots.UnionWith(manifest.OpaqueTypes);
        Effects = new(path, ContractInterface.Hash(bytes));
    }

    /// <summary>Summaries need declaring modules; effect-only selections need no summary premise.</summary>
    internal void Validate()
    {
        if (Contracts.Count > 0 && Sources.Count == 0 || Sources.Count > 0 && requested.Count == 0)
            throw new ArgumentException("Assumed summaries require declaring sources, and sources require calls.");
    }

    /// <summary>Reconstruct explicit options and the pinned effect-selection input for rechecking.</summary>
    internal IEnumerable<string> Arguments() =>
        Contracts.SelectMany(pair => new[] { ContractOption, pair.Key + "=" + pair.Value })
            .Concat(InterfaceEffects.SelectMany(selector => new[] { EffectOption, selector }))
            .Concat(Sources.SelectMany(pair => new[] { SourceOption, pair.Key + "=" + pair.Value }))
            .Concat(Effects is null ? [] : new[] { "--external-effects", Effects.Path });

    /// <summary>Resolve one scoped member, merging a summary and effect but never competing roles.</summary>
    internal Selection? Select(MethodReference reference)
    {
        if (DeclaringAssembly(reference.DeclaringType) is not { } assembly ||
            !byMember.TryGetValue((assembly, reference.DeclaringType.FullName, reference.Name), out var selectors))
            return null;
        Requested[] matches = [.. selectors.Where(item => MethodSelector.Matches(reference, item.Parsed))];
        if (matches.Length == 0) return null;
        if (matches.Select(item => item.InterfaceDispatch).Distinct().Count() != 1 ||
            matches.Count(item => item.Contract is not null) > 1 || matches.Count(item => item.Effect) > 1)
            throw new InvalidDataException("Ambiguous assumed calls: " +
                string.Join(", ", matches.Select(item => item.Selector)));
        Requested? summary = matches.SingleOrDefault(item => item.Contract is not null);
        return new(summary?.Selector ?? matches[0].Selector, summary?.Contract,
            matches.Any(item => item.Effect), matches[0].InterfaceDispatch);
    }

    /// <summary>Whether the selected type is assumed to be an interface receiver.</summary>
    internal bool Declares(TypeReference type) =>
        interfaceTypes.Contains(type.FullName) && DeclaringAssembly(type) is not null;

    internal bool Receives(TypeReference type) =>
        Declares(type) && !type.IsValueType && type.Scope is AssemblyNameReference scope &&
        PinnedAssemblies.Active is { } pins && pins.ModuleOf(type) is null && !pins.IsPlatform(scope);

    /// <summary>The shared declaring sources, staged and pinned by ordinary import verification.</summary>
    internal SortedDictionary<string, string> ReadModules() =>
        new(Sources.ToDictionary(pair => pair.Key, pair => File.ReadAllText(pair.Value, Encoding.UTF8)),
            StringComparer.Ordinal);

    /// <summary>One replayable selection record for summaries, interface effects and declaring sources.</summary>
    internal Inputs DescribeInputs(string directory) =>
        new([.. Contracts.Select(pair => new ContractInput(pair.Key, pair.Value))],
            [.. InterfaceEffects], [.. Sources.Select(pair => new ModuleInput(pair.Key,
                Path.GetRelativePath(directory, pair.Value).Replace('\\', '/'),
                ContractInterface.Hash(File.ReadAllBytes(pair.Value))))]);
}
