using System.Text;
using Mono.Cecil;

namespace Nethermind.LeanCIL;

/// <summary>
/// The contracts and effects a caller selects for interface members it reaches through `callvirt`.
/// </summary>
/// <remarks>
/// Each called member binds one import slot. Only a contract contributes to `Extracted.ImportsHold`.
/// </remarks>
internal sealed class InterfaceAssumptions
{
    internal const string ContractOption = "--assume-interface-contract";
    internal const string SourceOption = "--assume-interface-source";
    internal const string EffectOption = "--assume-interface-effect";

    [ThreadStatic]
    static InterfaceAssumptions? active;

    /// <summary>Makes these assumptions the ones <see cref="Opaque"/> reads until the scope is disposed.</summary>
    internal IDisposable Activate(PinnedAssemblies pins)
    {
        BindScopes(pins);
        return SetActive(this);
    }

    /// <summary>A library body must validate independently of its caller's opaque receivers.</summary>
    internal static IDisposable WithoutCaller() => SetActive(null);

    static IDisposable SetActive(InterfaceAssumptions? current)
    {
        var previous = active;
        active = current;
        return new Scope(() => active = previous);
    }

    sealed class Scope(Action restore) : IDisposable
    {
        public void Dispose() => restore();
    }

    /// <summary>Whether the active extraction holds values of <paramref name="type"/> as opaque receivers.</summary>
    internal static bool Opaque(TypeReference type) => active?.Receives(type) == true;

    /// <summary>The contract constant of each member selector.</summary>
    internal SortedDictionary<string, string> Contracts { get; } = new(StringComparer.Ordinal);
    /// <summary>The full path of each contract module's source.</summary>
    internal SortedDictionary<string, string> Sources { get; } = new(StringComparer.Ordinal);
    /// <summary>Only command line selections are replayed separately from the pinned manifest.</summary>
    internal SortedSet<string> Effects { get; } = new(StringComparer.Ordinal);
    sealed record Request(string Selector, string? Scope, MethodSelector.Parsed Parsed, bool Effect,
        string? Assembly = null);
    readonly List<Request> requested = [];
    readonly Dictionary<(AssemblyName Assembly, string Type, string Method), List<Request>> byMember = [];
    readonly Dictionary<string, HashSet<AssemblyName>> declaringTypes = new(StringComparer.Ordinal);
    readonly HashSet<(AssemblyName Assembly, string Type)> admitted = [];
    readonly HashSet<(AssemblyName Assembly, string Type)> pending = [];
    readonly Dictionary<string, string> reached = new(StringComparer.Ordinal);
    bool validated;

    /// <summary>Each selector must name a single assembly across the selected and pinned images.</summary>
    void BindScopes(PinnedAssemblies pins)
    {
        if (requested.Count == 0) return;
        var references = pins.Modules.SelectMany(module => module.GetTypeReferences())
            .Where(type => type.Scope is AssemblyNameReference && declaringTypes.ContainsKey(type.FullName))
            .ToLookup(type => type.FullName, type =>
                (Type: type, Assembly: AssemblyName.OfScope(type, pins.IdentityMetadata(type.Module))));
        foreach (var request in requested)
        {
            var (selector, scope, parsed, effect, fullName) = request;
            var owners = references[parsed.Type];
            var candidates = owners.Select(owner => owner.Assembly).OfType<AssemblyName>()
                .Where(name => (scope is null || name.ScopeText() == scope) &&
                    (fullName is null || name.ToDisplay() == fullName)).Distinct().ToArray();
            if (fullName is not null && !references.Contains(parsed.Type)) continue;
            if (fullName is not null && candidates.Length == 0)
                throw new InvalidDataException("External effect assembly or signature mismatch: " + selector);
            if (candidates.Length == 0)
                throw new InvalidDataException("No assembly reference matches the assumed interface: " + selector);
            if (candidates.Length > 1)
                throw new InvalidDataException("Ambiguous assumed interface assembly: " + selector +
                    "; qualify the member with [name,version] or [name,version,culture,publicKeyToken].");
            var assembly = candidates[0];
            if (effect && !owners.Any(owner => owner.Assembly == assembly && External(owner.Type, pins))) continue;
            declaringTypes[parsed.Type].Add(assembly);
            if (!effect) admitted.Add((assembly, parsed.Type));
            var key = (assembly, parsed.Type, parsed.Method);
            if (!byMember.TryGetValue(key, out var selectors)) byMember.Add(key, selectors = []);
            selectors.Add(request);
        }
    }

    static bool External(TypeReference owner, PinnedAssemblies pins) =>
        owner.Scope is AssemblyNameReference scope && pins.ModuleOf(owner) is null && !pins.IsPlatform(scope);

    /// <summary>The exact AssemblyRef of an interface receiver named by a bound selector.</summary>
    AssemblyName? DeclaringAssembly(TypeReference type)
    {
        if (type is TypeSpecification || type.Scope is not AssemblyNameReference ||
            !declaringTypes.TryGetValue(type.FullName, out var assemblies) ||
            PinnedAssemblies.Active is not { } pins) return null;
        var scope = AssemblyName.OfScope(type, pins.IdentityMetadata(type.Module));
        return scope is not null && assemblies.Contains(scope) ? scope : null;
    }

    internal static bool Names(string option) => option is ContractOption or SourceOption or EffectOption;

    static (string? Scope, MethodSelector.Parsed Parsed) Parse(string key)
    {
        int end = key.StartsWith('[') ? key.IndexOf(']') : -1;
        if (key.StartsWith('[') && end < 2)
            throw new ArgumentException("Invalid assumed interface assembly scope: " + key);
        return (end < 0 ? null : key[..(end + 1)], MethodSelector.Parse(key[(end + 1)..]));
    }

    internal void AddManifestEffect(string assembly, string signature, MethodSelector.Parsed parsed)
    {
        requested.Add(new(signature, null, parsed, true, assembly));
        declaringTypes.TryAdd(parsed.Type, []);
    }

    /// <summary>Records one option; a relative source path resolves against <paramref name="directory"/>.</summary>
    internal void Add(string option, string value, string? directory = null)
    {
        if (option == EffectOption)
        {
            if (string.IsNullOrWhiteSpace(value) || value.StartsWith("--", StringComparison.Ordinal))
                throw new ArgumentException(option + " requires Type::Member(parameters).");
            string selector = value.Trim();
            var (scope, parsed) = Parse(selector);
            ExternalEffects.ValidateShape(parsed);
            if (!Effects.Add(selector)) throw new ArgumentException("Duplicate interface effect: " + selector);
            requested.Add(new(selector, scope, parsed, true));
            declaringTypes.TryAdd(parsed.Type, []);
            return;
        }
        // A selector and a module name never contain `=`; a source path may.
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
            var (scope, parsed) = Parse(key);
            if (!ContractInterface.Constant(named))
                throw new ArgumentException("Invalid assumed interface contract constant: " + named);
            if (!Contracts.TryAdd(key, named))
                throw new ArgumentException("Duplicate assumed interface contract: " + key);
            requested.Add(new(key, scope, parsed, false));
            declaringTypes.TryAdd(parsed.Type, []);
            return;
        }
        if (!ContractInterface.ModuleName(key))
            throw new ArgumentException("Invalid assumed interface contract module name: " + key);
        if (Sources.Keys.Any(existing => string.Equals(existing, key, StringComparison.OrdinalIgnoreCase)))
            throw new ArgumentException("Duplicate assumed interface contract module: " + key);
        Sources.Add(key, Path.GetFullPath(named, directory ?? Directory.GetCurrentDirectory()));
    }

    /// <summary>Rejects a contract without a module to state it, or a module without a contract.</summary>
    internal void Validate()
    {
        if ((Contracts.Count == 0) != (Sources.Count == 0))
            throw new ArgumentException(ContractOption + " and " + SourceOption + " must be supplied together.");
    }

    /// <summary>The options as `extract` arguments, so a confirming extraction assumes the same contracts.</summary>
    internal IEnumerable<string> Arguments() =>
        Contracts.SelectMany(pair => new[] { ContractOption, pair.Key + "=" + pair.Value })
            .Concat(Effects.SelectMany(selector => new[] { EffectOption, selector }))
            .Concat(Sources.SelectMany(pair => new[] { SourceOption, pair.Key + "=" + pair.Value }));

    /// <summary>One contract and one effect may select the same instance member.</summary>
    internal (string? Contract, string? Effect) Select(MethodReference reference)
    {
        if (DeclaringAssembly(reference.DeclaringType) is not { } assembly ||
            !byMember.TryGetValue((assembly, reference.DeclaringType.FullName, reference.Name), out var selectors))
            return default;
        var matches = selectors.Where(entry => MethodSelector.Matches(reference, entry.Parsed)).ToArray();
        var contracts = matches.Where(item => !item.Effect).Select(item => item.Selector).ToArray();
        var effects = matches.Where(item => item.Effect).Select(item => item.Selector).ToArray();
        if (contracts.Length > 1)
            throw new InvalidDataException("Ambiguous assumed interface contracts: " + string.Join(", ", contracts));
        if (effects.Length > 1)
            throw new InvalidDataException("Duplicate interface effect: " + string.Join(", ", effects));
        if (matches.Length == 0 && selectors.Any(item => item.Effect))
            throw new InvalidDataException("External effect assembly or signature mismatch: " + reference.FullName);
        return (contracts.SingleOrDefault(), effects.SingleOrDefault());
    }

    /// <summary>An effect can justify opaque receivers only after a checked call reaches its exact slot.</summary>
    internal void AdmitEffect(MethodReference reference, string selector)
    {
        if (!reached.TryAdd(selector, reference.FullName) && reached[selector] != reference.FullName)
            throw new InvalidDataException("Ambiguous assumed interface effect: " + selector);
        var owner = reference.DeclaringType;
        var key = (DeclaringAssembly(owner)!, owner.FullName);
        admitted.Add(key);
        pending.Remove(key);
    }

    /// <summary>Signatures precede calls in the walk. Refuse any receiver left without a reached effect.</summary>
    internal void Complete()
    {
        if (pending.Count != 0)
            throw new InvalidDataException("Unreached interface effect cannot admit receiver: " + pending.First().Type);
        validated = true;
    }

    /// <summary>
    /// Whether a selector names a member of <paramref name="type"/>, so its values are opaque receivers.
    /// </summary>
    internal bool Declares(TypeReference type) => DeclaringAssembly(type) is not null;

    /// <summary>
    /// Whether a parameter of <paramref name="type"/> holds an opaque receiver: a reference type of an assembly outside
    /// the extraction that declares a member with an assumed contract or a reached effect.
    /// </summary>
    /// <remarks>
    /// The caller assumes the declared type is an interface. The platform table records that assumption without
    /// loading an implementation.
    /// </remarks>
    bool Receives(TypeReference type)
    {
        if (DeclaringAssembly(type) is not { } assembly || type.IsValueType ||
            PinnedAssemblies.Active is not { } pins || !External(type, pins)) return false;
        var key = (assembly, type.FullName);
        if (admitted.Contains(key)) return true;
        if (validated) return false;
        pending.Add(key);
        return true;
    }

    /// <summary>The source of each contract module.</summary>
    internal SortedDictionary<string, string> ReadModules() =>
        new(Sources.ToDictionary(pair => pair.Key, pair => File.ReadAllText(pair.Value, Encoding.UTF8)),
            StringComparer.Ordinal);
}
