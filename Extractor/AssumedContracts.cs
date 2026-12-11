using System.Text.Json;
using System.Text.Json.Serialization;
using Mono.Cecil;

namespace Nethermind.LeanCIL;

/// <summary>
/// The methods of the extracted assemblies whose contracts a caller assumes in place of their bodies, read from the
/// file `extract --assume-contracts` names, with the Lean modules that declare those contracts.
/// </summary>
/// <remarks>
/// A call or callvirt that names an assumed method is bound to an import slot instead of entering its body, so the
/// caller's theorem holds given the contract, exactly as for a published import. A virtual or abstract method stands
/// for every override it may dispatch to. The modules are staged with every extraction that names the file, also one
/// that never calls an assumed method, so the proof of the assumed method itself can state the same contract.
/// </remarks>
internal sealed class AssumedContracts
{
    /// <summary>One assumed method: its selector, contract constant, kind and the reason it is assumed.</summary>
    internal sealed record Entry(string method, string contract, string assumption, string? kind = null);

    /// <summary>A Lean module of the file: its name and its source path, relative to the file.</summary>
    internal sealed record Module(string name, string path);

    sealed record Manifest(int schema, Module[] modules, Entry[] contracts);

    /// <summary>An assumed method resolved in a pinned assembly, with that assembly's path and hash.</summary>
    internal sealed record Resolved(Entry Entry, MethodDefinition Definition, string AssemblyIdentity,
        string ImplementationPath, string ImplementationSha256)
    {
        internal string Kind => Entry.kind ?? "method";
    }

    static readonly JsonSerializerOptions Json = new() { UnmappedMemberHandling = JsonUnmappedMemberHandling.Disallow };

    internal string Path { get; }
    internal string Sha256 { get; }
    /// <summary>The declaring modules by name, as source text.</summary>
    internal SortedDictionary<string, string> Modules { get; } = new(StringComparer.Ordinal);
    readonly Dictionary<(string Assembly, int Token), Resolved> byMethod = [];

    AssumedContracts(string path, string sha256)
    {
        Path = path;
        Sha256 = sha256;
    }

    /// <summary>
    /// Reads the file at <paramref name="path"/> and resolves each selector in exactly one assembly of
    /// <paramref name="assemblies"/>, the selected assembly first.
    /// </summary>
    internal static AssumedContracts Read(string path,
        IReadOnlyList<(ModuleDefinition Module, string Path, string Sha256)> assemblies)
    {
        byte[] bytes = File.ReadAllBytes(path);
        Manifest manifest;
        try
        {
            manifest = JsonSerializer.Deserialize<Manifest>(bytes, Json)
                ?? throw new InvalidDataException("Empty assumed contracts file.");
        }
        catch (JsonException error)
        {
            throw new InvalidDataException("Invalid assumed contracts file " + CliPaths.Display(path) + ": " +
                error.Message, error);
        }
        if (manifest.schema != 1 || manifest.modules is not { Length: > 0 } ||
            manifest.contracts is not { Length: > 0 })
            throw new InvalidDataException("An assumed contracts file has schema 1, modules and contracts.");
        AssumedContracts assumed = new(System.IO.Path.GetFullPath(path), ContractInterface.Hash(bytes));
        string directory = System.IO.Path.GetDirectoryName(assumed.Path)!;
        Dictionary<string, string> spellings = new(StringComparer.OrdinalIgnoreCase);
        foreach (Module module in manifest.modules)
        {
            if (module?.name is not { } name || !ContractInterface.ModuleName(name) ||
                string.IsNullOrWhiteSpace(module.path))
                throw new InvalidDataException("Invalid assumed contract module: " + module?.name);
            if (!spellings.TryAdd(name, name))
                throw new InvalidDataException("Duplicate assumed contract module: " + name);
            assumed.Modules.Add(name, File.ReadAllText(System.IO.Path.GetFullPath(module.path, directory)));
        }
        foreach (Entry entry in manifest.contracts)
        {
            if (entry?.method is null || entry.contract is null || !ContractInterface.Constant(entry.contract) ||
                string.IsNullOrWhiteSpace(entry.assumption) || entry.kind is not (null or "method" or "outcome"))
                throw new InvalidDataException("An assumed contract names a method, a contract constant, an " +
                    "assumption and optionally its kind, method or outcome: " + entry?.method);
            List<(MethodDefinition Method, (ModuleDefinition Module, string Path, string Sha256) Pin)> matches = [];
            foreach (var pin in assemblies)
            {
                try { matches.Add((MethodSelector.Resolve(pin.Module, entry.method), pin)); }
                // Another pinned assembly may define the method; an ambiguous selector still fails.
                catch (InvalidDataException error) when (assemblies.Count > 1 &&
                    error.Message.StartsWith("No method matches", StringComparison.Ordinal)) { }
            }
            if (matches.Count != 1)
                throw new InvalidDataException((matches.Count == 0 ? "No" : "More than one") +
                    " pinned assembly defines the assumed method " + entry.method);
            var (definition, owner) = matches[0];
            if (definition.IsConstructor || definition.HasGenericParameters ||
                definition.DeclaringType.HasGenericParameters)
                throw new InvalidDataException("An assumed method is a non-generic method other than a constructor: " +
                    definition.FullName);
            string assembly = owner.Module.Assembly.Name.FullName;
            if (!assumed.byMethod.TryAdd((assembly, definition.MetadataToken.ToInt32()),
                    new(entry, definition, assembly, owner.Path, owner.Sha256)))
                throw new InvalidDataException("Duplicate assumed method: " + definition.FullName);
        }
        return assumed;
    }

    /// <summary>
    /// The file at <paramref name="path"/> and the module sources it names, whose change selects a gate that names
    /// it; none when <paramref name="path"/> is null, and only the file itself when it does not parse.
    /// </summary>
    internal static string[] Files(string? path)
    {
        if (path is null) return [];
        try
        {
            Manifest? manifest = JsonSerializer.Deserialize<Manifest>(File.ReadAllBytes(path), Json);
            string directory = System.IO.Path.GetDirectoryName(path)!;
            return [path, .. (manifest?.modules ?? []).Where(module => module?.path is not null)
                .Select(module => System.IO.Path.GetFullPath(module.path, directory))];
        }
        catch (Exception error) when (error is JsonException or IOException) { return [path]; }
    }

    /// <summary>The assumed method <paramref name="definition"/> names, if any.</summary>
    internal Resolved? Find(MethodDefinition definition) => byMethod.GetValueOrDefault(
        (definition.Module.Assembly.Name.FullName, definition.MetadataToken.ToInt32()));

    /// <summary>The scoped identity of an assumed method, as reports and its import slot name it.</summary>
    internal static string Identity(Resolved resolved) =>
        resolved.AssemblyIdentity + "::" + resolved.Definition.FullName;
}
