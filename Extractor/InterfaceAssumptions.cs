using System.Text;
using Mono.Cecil;

namespace Nethermind.LeanCIL;

/// <summary>
/// The contracts a caller assumes of every implementation of an interface member it reaches through `callvirt`, from
/// `--assume-interface-contract`, and the Lean modules stating them, from `--assume-interface-source`.
/// </summary>
/// <remarks>
/// Each called member binds an import slot whose `MethodContract.Holds` joins `Extracted.ImportsHold`. No
/// implementation, publisher or deployment check discharges it: the caller theorem stays conditional on it.
/// </remarks>
internal sealed class InterfaceAssumptions
{
    internal const string ContractOption = "--assume-interface-contract";
    internal const string SourceOption = "--assume-interface-source";

    /// <summary>One assumed contract a reachable call binds.</summary>
    /// <param name="Identity">The external identity: the declaring assembly, then Cecil's full member name.</param>
    /// <param name="Member">The selector that named the member.</param>
    /// <param name="ContractConstant">The `MethodContract` the caller assumes of every implementation.</param>
    internal sealed record Binding(string Identity, string Member, string ContractConstant, int ParameterCount,
        bool ReturnsValue);

    [ThreadStatic]
    static InterfaceAssumptions? active;

    /// <summary>Makes these assumptions the ones <see cref="Opaque"/> reads until the scope is disposed.</summary>
    internal IDisposable Activate(PinnedAssemblies pins)
    {
        BindScopes(pins);
        var previous = active;
        active = this;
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
    readonly List<(string Selector, string? Scope, MethodSelector.Parsed Parsed)> requested = [];
    readonly Dictionary<(AssemblyName Assembly, string Type, string Method),
        List<(string Selector, MethodSelector.Parsed Parsed)>> byMember = [];
    readonly Dictionary<string, HashSet<AssemblyName>> declaringTypes = new(StringComparer.Ordinal);

    /// <summary>Each selector must name a single assembly across the selected and pinned images.</summary>
    void BindScopes(PinnedAssemblies pins)
    {
        if (requested.Count == 0) return;
        var references = pins.Modules.SelectMany(module => module.GetTypeReferences())
            .Where(type => type.Scope is AssemblyNameReference && declaringTypes.ContainsKey(type.FullName))
            .ToLookup(type => type.FullName, type => AssemblyName.OfScope(type, pins.IdentityMetadata(type.Module)));
        foreach (var (selector, scope, parsed) in requested)
        {
            var candidates = references[parsed.Type].OfType<AssemblyName>()
                .Where(name => scope is null || name.ScopeText() == scope).Distinct().ToArray();
            if (candidates.Length == 0)
                throw new InvalidDataException("No assembly reference matches the assumed interface: " + selector);
            if (candidates.Length > 1)
                throw new InvalidDataException("Ambiguous assumed interface assembly: " + selector +
                    "; qualify the member with [name,version] or [name,version,culture,publicKeyToken].");
            var assembly = candidates[0];
            declaringTypes[parsed.Type].Add(assembly);
            var key = (assembly, parsed.Type, parsed.Method);
            if (!byMember.TryGetValue(key, out var selectors)) byMember.Add(key, selectors = []);
            selectors.Add((selector, parsed));
        }
    }

    /// <summary>The exact AssemblyRef of an interface receiver named by a bound selector.</summary>
    AssemblyName? DeclaringAssembly(TypeReference type)
    {
        if (type is TypeSpecification || type.Scope is not AssemblyNameReference ||
            !declaringTypes.TryGetValue(type.FullName, out var assemblies) ||
            PinnedAssemblies.Active is not { } pins) return null;
        var scope = AssemblyName.OfScope(type, pins.IdentityMetadata(type.Module));
        return scope is not null && assemblies.Contains(scope) ? scope : null;
    }

    internal static bool Names(string option) => option is ContractOption or SourceOption;

    /// <summary>Records one option; a relative source path resolves against <paramref name="directory"/>.</summary>
    internal void Add(string option, string value, string? directory = null)
    {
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
            int end = key.StartsWith('[') ? key.IndexOf(']') : -1;
            if (key.StartsWith('[') && end < 2)
                throw new ArgumentException("Invalid assumed interface assembly scope: " + key);
            var parsed = MethodSelector.Parse(key[(end + 1)..]);
            if (!ContractInterface.Constant(named))
                throw new ArgumentException("Invalid assumed interface contract constant: " + named);
            if (!Contracts.TryAdd(key, named))
                throw new ArgumentException("Duplicate assumed interface contract: " + key);
            requested.Add((key, end < 0 ? null : key[..(end + 1)], parsed));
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
            .Concat(Sources.SelectMany(pair => new[] { SourceOption, pair.Key + "=" + pair.Value }));

    /// <summary>
    /// The selector naming <paramref name="reference"/>; two selectors naming one member are rejected.
    /// </summary>
    internal string? SelectorOf(MethodReference reference)
    {
        if (DeclaringAssembly(reference.DeclaringType) is not { } assembly ||
            !byMember.TryGetValue((assembly, reference.DeclaringType.FullName, reference.Name), out var selectors))
            return null;
        string[] matches =
            [.. selectors.Where(entry => MethodSelector.Matches(reference, entry.Parsed))
                .Select(entry => entry.Selector)];
        return matches.Length switch
        {
            0 => null,
            1 => matches[0],
            _ => throw new InvalidDataException("Ambiguous assumed interface contracts: " + string.Join(", ", matches))
        };
    }

    /// <summary>The contract assumed of <paramref name="reference"/>, or null when none names it.</summary>
    internal string? ContractOf(MethodReference reference) =>
        SelectorOf(reference) is { } selector ? Contracts[selector] : null;

    /// <summary>
    /// Whether a selector names a member of <paramref name="type"/>, so its values are opaque receivers.
    /// </summary>
    internal bool Declares(TypeReference type) => DeclaringAssembly(type) is not null;

    /// <summary>
    /// Whether a parameter of <paramref name="type"/> holds an opaque receiver: a reference type of an assembly outside
    /// the extraction that declares a member with an assumed contract.
    /// </summary>
    /// <remarks>
    /// The assembly is not read: the platform table states the type as an interface as part of the assumption, and the
    /// contract covers every body the runtime can select for the member, whatever its declaring type.
    /// </remarks>
    internal bool Receives(TypeReference type) =>
        Declares(type) && !type.IsValueType && type.Scope is AssemblyNameReference scope &&
        PinnedAssemblies.Active is { } pins && pins.ModuleOf(type) is null && !pins.IsPlatform(scope);

    /// <summary>The source of each contract module.</summary>
    internal SortedDictionary<string, string> ReadModules() =>
        new(Sources.ToDictionary(pair => pair.Key, pair => File.ReadAllText(pair.Value, Encoding.UTF8)),
            StringComparer.Ordinal);
}
