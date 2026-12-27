using System.Text;
using System.Text.Encodings.Web;
using System.Text.Json;
using System.Text.RegularExpressions;
using Mono.Cecil;

namespace Nethermind.LeanCIL;

// Runs extraction and its validators over explicit method/profile pairs; it never checks a proof.
internal static partial class Blockers
{
    internal const string Usage = "Usage: leancil blockers assembly.dll --manifest manifest.json " +
        "[--output blockers.json] [--assembly 'assembly name or full identity'] [--reference Lib.dll]... " +
        "[--import Lib.leancil.contracts]... [--import-implementation Lib=path]... [--import-sha256 Lib=hex]... " +
        "[--import-interface-sha256 Lib=hex]... [--external-effects manifest.json]";
    // Manifest keys that carry the import options, in the order `extract` names them.
    static readonly (string Key, string Option)[] ImportKeys =
    [
        ("imports", "--import"), ("importImplementations", "--import-implementation"),
        ("importSha256", "--import-sha256"), ("importInterfaceSha256", "--import-interface-sha256")
    ];
    const string Disclaimer = "Admission only: admitted entries are extractable under their profile; nothing here is proved.";

    /// <summary>One occurrence of a blocker: the method and instruction it names, its source line and its
    /// diagnostic.</summary>
    internal sealed record Site(string Method, int? IlOffset, string? Instruction, string? Source, string Message);

    sealed class ChainComparer : IEqualityComparer<string[]>
    {
        internal static readonly ChainComparer Instance = new();
        public bool Equals(string[]? left, string[]? right) => ReferenceEquals(left, right) ||
            left is not null && right is not null && left.SequenceEqual(right, StringComparer.Ordinal);
        public int GetHashCode(string[] chain)
        {
            var hash = new HashCode();
            foreach (var method in chain) hash.Add(method, StringComparer.Ordinal);
            return hash.ToHashCode();
        }
    }

    sealed class Reach(string signature, string profile)
    {
        readonly HashSet<string[]> knownChains = new(ChainComparer.Instance);
        internal string Signature { get; } = signature;
        internal string Profile { get; } = profile;
        internal List<string[]> Chains { get; } = [];
        internal void AddChain(string[] chain)
        {
            if (knownChains.Add(chain)) Chains.Add(chain);
        }
    }

    // Lists retain discovery order; indexes only decide whether an occurrence is new.
    sealed class Finding(string construct)
    {
        readonly HashSet<Site> knownSites = [];
        readonly Dictionary<(string Signature, string Profile), Reach> knownEntries = [];
        internal string Construct { get; } = construct;
        internal List<Site> Sites { get; } = [];
        internal List<Reach> Entries { get; } = [];
        internal string Id { get; set; } = "";

        internal void Add(Site site, string signature, string profile, string[] chain)
        {
            if (knownSites.Add(site)) Sites.Add(site);
            if (!knownEntries.TryGetValue((signature, profile), out var reach))
            {
                reach = new(signature, profile);
                knownEntries.Add((signature, profile), reach);
                Entries.Add(reach);
            }
            reach.AddChain(chain);
        }
    }
    sealed record Outcome(string? Signature, string? Profile, string Status, string? Method, string? Reason,
        int? ReachableMethods, List<Finding> Findings)
    {
        internal string[] TypeArguments { get; init; } = [];
        // Names, not definitions: a definition holds its extraction's whole module alive across every later entry.
        /// <summary>The full names of the extracted methods, each defined from its decoder.</summary>
        internal string[] DecodedMethods { get; init; } = [];
    }

    static string Option(string[] args, ref int index)
    {
        var name = args[index];
        if (++index == args.Length || string.IsNullOrWhiteSpace(args[index]) || args[index].StartsWith("--", StringComparison.Ordinal))
            throw new ArgumentException($"{name} requires a value.\n{Usage}");
        return args[index];
    }

    static string? Text(JsonElement entry, string name) =>
        entry.TryGetProperty(name, out var value) && value.ValueKind == JsonValueKind.String && !string.IsNullOrWhiteSpace(value.GetString())
            ? value.GetString() : null;

    internal static int Run(string[] args)
    {
        string? assemblyPath = null, manifestPath = null, outputPath = null, expectedAssembly = null;
        string? externalEffectsPath = null;
        List<string> referencePaths = [];
        ImportOptions imports = new();
        for (var index = 0; index < args.Length; index++)
        {
            switch (args[index])
            {
                case var option when ImportOptions.Names(option): imports.Add(option, Option(args, ref index)); break;
                case "--manifest" when manifestPath is null: manifestPath = Option(args, ref index); break;
                case "--output" when outputPath is null: outputPath = Option(args, ref index); break;
                case "--assembly" when expectedAssembly is null: expectedAssembly = Option(args, ref index); break;
                case "--reference": referencePaths.Add(Path.GetFullPath(Option(args, ref index))); break;
                case "--external-effects" when externalEffectsPath is null:
                    externalEffectsPath = Path.GetFullPath(Option(args, ref index));
                    break;
                case var option when option.StartsWith("--", StringComparison.Ordinal):
                    throw new ArgumentException($"Unknown or duplicate option: {option}\n{Usage}");
                default:
                    if (assemblyPath is not null) throw new ArgumentException(Usage);
                    assemblyPath = args[index];
                    break;
            }
        }
        if (assemblyPath is null || manifestPath is null) throw new ArgumentException(Usage);
        using ExternalEffects? externalEffects =
            externalEffectsPath is null ? null : new(externalEffectsPath);
        manifestPath = Path.GetFullPath(manifestPath);
        var manifestDirectory = Path.GetDirectoryName(manifestPath)!;
        outputPath = Path.GetFullPath(outputPath ?? Path.Combine(manifestDirectory, "blockers.json"));

        using var manifest = JsonDocument.Parse(File.ReadAllText(manifestPath));
        var root = manifest.RootElement;
        if (root.ValueKind != JsonValueKind.Object || !root.TryGetProperty("entries", out var entries) || entries.ValueKind != JsonValueKind.Array ||
            root.EnumerateObject().Any(p => p.Name is not ("entries" or "initializedTypes" or "references") &&
                !ImportKeys.Any(key => key.Key == p.Name)))
            throw new InvalidDataException("Blocker manifest must be an object with an `entries` array, " +
                "optional `initializedTypes`, `references`, `imports`, `importImplementations`, `importSha256` " +
                "and `importInterfaceSha256`.");
        // Paths in the manifest are relative to it; hashes and the names they key are taken as written.
        foreach (var (key, option) in ImportKeys)
            if (root.TryGetProperty(key, out var values))
                foreach (var value in key == "imports" ? (values.Deserialize<string[]>() ?? []) :
                        (values.Deserialize<Dictionary<string, string>>() ?? [])
                            .Select(pair => pair.Key + "=" + pair.Value))
                    imports.Add(option, value, manifestDirectory);
        if (root.TryGetProperty("references", out var listed))
            referencePaths.AddRange((listed.Deserialize<string[]>() ?? [])
                .Select(path => Path.GetFullPath(path, manifestDirectory)));
        var initializedTypes = root.TryGetProperty("initializedTypes", out var types)
            ? new SortedSet<string>(types.Deserialize<string[]>() ?? [], StringComparer.Ordinal) : new SortedSet<string>(StringComparer.Ordinal);

        // Each admitted entry is extracted again; the batch reads and hashes the image, PDB and extractor once.
        var batch = new Program.ExtractionBatch();
        var image = batch.ReadAssembly(assemblyPath);
        image.ValidateSignatures();
        var assembly = image.Bytes;
        string identity, symbols;
        Guid mvid;
        using (var probe = ModuleDefinition.ReadModule(new MemoryStream(assembly)))
        {
            identity = probe.Assembly?.Name.FullName ?? throw new InvalidDataException("Input must contain assembly metadata.");
            mvid = probe.Mvid;
            symbols = Symbols.Read(probe, assemblyPath, out _, batch.ReadPdb) is { } origin
                ? origin == "embedded" ? "embedded portable PDB" : "portable PDB " + origin : "none";
        }

        var findings = new Dictionary<string, Finding>(StringComparer.Ordinal);
        var outcomes = new List<Outcome>();
        // Chains repeat the same methods across entries; one name per method keeps the report's memory linear.
        var names = new Dictionary<MethodDefinition, string>(ReferenceEqualityComparer.Instance);
        string NameOf(MethodDefinition method) =>
            names.TryGetValue(method, out var name) ? name : names[method] = method.FullName;
        // One module serves every entry, so per-method analyses are computed once; each entry's
        // operand rewrites are undone before the next entry is validated.
        var references = referencePaths.Distinct(StringComparer.Ordinal).ToArray();
        using var pinned = new PinnedAssemblies(image,
            references.Select(path => new PinnedAssemblies.Source(path)), batch);
        var module = pinned.Selected;
        Symbols.Read(module, assemblyPath, out _, batch.ReadPdb);
        foreach (var entry in entries.EnumerateArray())
        {
            var signature = entry.ValueKind == JsonValueKind.Object ? Text(entry, "signature") : null;
            var profileName = entry.ValueKind == JsonValueKind.Object ? Text(entry, "profile") : null;
            Outcome NotChecked(string reason) => new(signature, profileName, "notChecked", null, reason, null, []);
            if (entry.ValueKind != JsonValueKind.Object ||
                entry.EnumerateObject().Any(p => p.Name is not ("signature" or "profile" or "typeArguments")))
            {
                outcomes.Add(NotChecked(
                    "Entry must be an object with only `signature`, `profile` and `typeArguments`."));
                continue;
            }
            string[] typeArguments = [];
            if (entry.TryGetProperty("typeArguments", out var arguments))
            {
                if (arguments.ValueKind != JsonValueKind.Array ||
                    arguments.EnumerateArray().Any(argument => argument.ValueKind != JsonValueKind.String ||
                        string.IsNullOrWhiteSpace(argument.GetString())))
                {
                    outcomes.Add(NotChecked("`typeArguments` must be an array of full type names."));
                    continue;
                }
                typeArguments = arguments.EnumerateArray().Select(argument => argument.GetString()!).ToArray();
            }
            if (signature is null || profileName is null)
            {
                outcomes.Add(NotChecked(signature is null ? "Missing method signature." : "Missing profile."));
                continue;
            }
            FeatureProfile profile;
            try
            {
                // A file profile is relative to the manifest, so the manifest checks the same pairs from any directory.
                profile = FeatureProfile.Select(profileName.StartsWith('@') ? "@" + Path.GetFullPath(profileName[1..], manifestDirectory) : profileName);
            }
            catch (Exception error)
            {
                outcomes.Add(NotChecked("Profile: " + error.Message));
                continue;
            }

            var blocked = new List<MetadataValidation.Blocked>();
            var rewrites = new List<(Mono.Cecil.Cil.Instruction Instruction, object Operand)>();
            MethodDefinition[] methods;
            try
            {
                List<ImportResolution.Source> sources = [];
                imports.AddSources(sources, pinned, assemblyPath, module, discover: true);
                using var resolution = new ImportResolution(sources);
                using var enumMetadata = EnumTypes.BeginScope();
                methods = MetadataValidation.Validate(module, expectedAssembly ?? identity, signature, profile,
                    initializedTypes, blocked, resolution, typeArguments,
                    type => resolution.ValidateByref(type, profile), rewrites);
            }
            catch (Exception error)
            {
                // Only selection, profile, assumption, import and assembly checks throw once blockers are collected.
                outcomes.Add(NotChecked(error.Message));
                continue;
            }
            finally
            {
                for (var index = rewrites.Count - 1; index >= 0; index--)
                    rewrites[index].Instruction.Operand = rewrites[index].Operand;
            }
            // `admitted` means exactly that `extract` succeeds, so an entry without blockers is extracted.
            Program.MethodDefinitions? definitions = null;
            if (blocked.Count == 0 && Extract(batch, assemblyPath, signature, profileName, manifestDirectory,
                    expectedAssembly, typeArguments, initializedTypes, references, imports, externalEffectsPath,
                    extracted => definitions = extracted) is { } rejected)
                blocked.Add(Rejection(methods[0], rejected));
            if (blocked.Count == 0)
            {
                string[] decoded = [.. definitions!.Methods.Select(method => method.FullName)];
                outcomes.Add(new(signature, profileName, "admitted", methods[0].FullName, null, methods.Length, [])
                    { TypeArguments = typeArguments, DecodedMethods = decoded });
                continue;
            }
            var entryFindings = new List<Finding>();
            var knownFindings = new HashSet<Finding>();
            foreach (var failure in blocked)
            {
                var construct = Construct(failure.Error.Message);
                if (!findings.TryGetValue(construct, out var finding)) findings[construct] = finding = new(construct);
                var site = SiteOf(failure);
                var chain = failure.Chain.Select(NameOf).ToArray();
                finding.Add(site, chain[0], profileName, chain);
                if (knownFindings.Add(finding)) entryFindings.Add(finding);
            }
            outcomes.Add(new(signature, profileName, "blocked", blocked[0].Chain[0].FullName, null, null, entryFindings)
                { TypeArguments = typeArguments });
        }

        // The most widely reached blockers lead; identifiers follow that order.
        var ordered = findings.Values.OrderByDescending(f => f.Entries.Count).ThenByDescending(f => f.Sites.Count)
            .ThenBy(f => f.Construct, StringComparer.Ordinal).ToArray();
        for (var i = 0; i < ordered.Length; i++) ordered[i].Id = $"B{i + 1}";
        var ranks = ordered.Select((finding, index) => (finding, index))
            .ToDictionary(pair => pair.finding, pair => pair.index);
        foreach (var outcome in outcomes) outcome.Findings.Sort((left, right) => ranks[left].CompareTo(ranks[right]));

        batch.RequireUnchanged();
        // A chain names each method by its index in `methods`, so a name is written once however many chains hold it.
        string[] methodTable = [.. ordered.SelectMany(f => f.Entries).SelectMany(r => r.Chains)
            .SelectMany(chain => chain).Distinct(StringComparer.Ordinal).Order(StringComparer.Ordinal)];
        var methodIndex = methodTable.Select((name, index) => (name, index))
            .ToDictionary(pair => pair.name, pair => pair.index, StringComparer.Ordinal);
        var report = new
        {
            schema = 2,
            note = Disclaimer,
            assemblyPath = Path.GetFullPath(assemblyPath),
            assemblyIdentity = identity,
            mvid,
            assemblySha256 = image.Hash,
            extractorSha256 = batch.ExtractorHash,
            externalEffectsSha256 = externalEffects?.Sha256,
            symbols,
            initializedTypes,
            counts = new
            {
                admitted = outcomes.Count(o => o.Status == "admitted"),
                blocked = outcomes.Count(o => o.Status == "blocked"),
                notChecked = outcomes.Count(o => o.Status == "notChecked")
            },
            entries = outcomes.Select(o => new
            {
                signature = o.Signature, typeArguments = o.TypeArguments, profile = o.Profile, status = o.Status,
                method = o.Method, reason = o.Reason,
                reachableMethods = o.ReachableMethods,
                decodedMethods = o.DecodedMethods,
                blockers = o.Findings.Select(f => f.Id)
            }),
            methods = methodTable,
            blockers = ordered.Select(f => new
            {
                id = f.Id, construct = f.Construct,
                sites = f.Sites.Select(s => new { method = s.Method, ilOffset = s.IlOffset, instruction = s.Instruction, source = s.Source, message = s.Message }),
                entries = f.Entries.Select(r => new
                {
                    signature = r.Signature, profile = r.Profile,
                    chains = r.Chains.Select(chain => chain.Select(name => methodIndex[name]))
                })
            })
        };
        Directory.CreateDirectory(Path.GetDirectoryName(outputPath)!);
        // Streamed, since the report can exceed the longest string the runtime allocates.
        using (var stream = File.Create(outputPath))
        {
            JsonSerializer.Serialize(stream, report,
                new JsonSerializerOptions { Encoder = JavaScriptEncoder.UnsafeRelaxedJsonEscaping });
            stream.WriteByte((byte)'\n');
        }
        Console.Write(Summary(identity, outcomes, ordered, outputPath));
        return 0;
    }

    /// <summary>The blocker of an entry whose extraction failed with `error`: an undecoded instruction names its
    /// method and instruction, and any other failure names the entry.</summary>
    internal static MetadataValidation.Blocked Rejection(MethodDefinition entry, Exception error) =>
        error is GenericEvidence.UndecodedInstruction undecoded
            ? new(undecoded.Method, undecoded.Refusal.At, error, [entry])
            : new(entry, null, error, [entry]);

    /// <summary>The construct a diagnostic reports: its first line without its site, so every occurrence of
    /// one construct shares one blocker.</summary>
    internal static string Construct(string message) =>
        SiteLabel.Replace(message.Split('\n')[0], "");

    /// <summary>The report site of a blocker, at its instruction or at the IL offset its message names.</summary>
    internal static Site SiteOf(MetadataValidation.Blocked failure)
    {
        var message = failure.Error.Message;
        int? offset = failure.At?.Offset ?? (OffsetLabel.Match(message) is { Success: true } label
            ? Convert.ToInt32(label.Groups[1].Value, 16) : null);
        return new(failure.Method.FullName, offset, failure.At?.ToString(),
            offset is int at ? Symbols.Location(failure.Method, at, Path.GetFileName) : null, message);
    }

    [GeneratedRegex(@"\bIL_[0-9a-f]{4,}: ")]
    private static partial Regex SiteLabel { get; }

    [GeneratedRegex(@"\bIL_([0-9a-f]{4,})\b")]
    private static partial Regex OffsetLabel { get; }

    // Runs `extract` with the entry's settings into a scratch directory; returns its failure, if any, and passes
    // the extracted methods to `definitions`.
    static Exception? Extract(Program.ExtractionBatch batch, string assemblyPath, string signature, string profileName,
        string manifestDirectory, string? expectedAssembly, string[] typeArguments,
        IEnumerable<string> initializedTypes, IEnumerable<string> references, ImportOptions imports,
        string? externalEffectsPath, Action<Program.MethodDefinitions> definitions)
    {
        var output = Path.Combine(Path.GetTempPath(), "leancil-blockers-" + Guid.NewGuid().ToString("N"));
        string profile = profileName.StartsWith('@') ? "@" + Path.GetFullPath(profileName[1..], manifestDirectory) :
            profileName;
        try
        {
            Program.RunQuietly(["extract", Path.GetFullPath(assemblyPath), signature, output, profile,
                .. expectedAssembly is null ? Array.Empty<string>() : ["--assembly", expectedAssembly],
                .. typeArguments.SelectMany(argument => new[] { "--type-argument", argument }),
                .. initializedTypes.SelectMany(type => new[] { "--assume-initialized", type }),
                .. references.SelectMany(path => new[] { "--reference", path }), .. imports.Arguments(),
                .. externalEffectsPath is null ? Array.Empty<string>() :
                    ["--external-effects", externalEffectsPath]], batch,
                definitions);
            return null;
        }
        catch (Exception error) { return error; }
        finally
        {
            if (Directory.Exists(output)) Directory.Delete(output, recursive: true);
        }
    }

    static string Summary(string identity, List<Outcome> outcomes, Finding[] findings, string outputPath)
    {
        static string Line(string text) => text.Split('\n')[0];
        static string Profile(string? profile) => profile is null ? "no profile" : profile.StartsWith('@') ? "@" + Path.GetFileName(profile[1..]) : profile;
        static string Count(int count, string one, string many) => $"{count} {(count == 1 ? one : many)}";
        var text = new StringBuilder();
        text.AppendLine($"Admission of {Count(outcomes.Count, "entry", "entries")} in {identity}: " +
            $"{outcomes.Count(o => o.Status == "admitted")} admitted, {outcomes.Count(o => o.Status == "blocked")} blocked, " +
            $"{outcomes.Count(o => o.Status == "notChecked")} not checked");
        foreach (var outcome in outcomes)
            text.AppendLine($"  {outcome.Status switch { "admitted" => "admitted   ", "blocked" => "blocked    ", _ => "not checked" }} " +
                $"{(outcome.Method is { } method ? Short(method) : outcome.Signature ?? "(no signature)")}" +
                (outcome.Method is not null || outcome.TypeArguments.Length == 0 ? "" :
                    $"<{string.Join(", ", outcome.TypeArguments.Select(Short))}>") +
                $" [{Profile(outcome.Profile)}]" +
                (outcome.Status == "admitted" ? $" ({Count(outcome.ReachableMethods!.Value, "reachable method", "reachable methods")})" :
                 outcome.Status == "blocked" ? ": " + string.Join(", ", outcome.Findings.Select(f => f.Id)) :
                 ": " + Line(outcome.Reason!)));
        if (findings.Length > 0) text.AppendLine($"Blockers ({findings.Length} distinct):");
        foreach (var finding in findings)
        {
            text.AppendLine($"  {finding.Id} {finding.Construct}");
            text.AppendLine($"     {Count(finding.Entries.Count, "entry", "entries")}, {Count(finding.Sites.Count, "site", "sites")}; profiles: " +
                string.Join(", ", finding.Entries.Select(r => Profile(r.Profile)).Distinct()));
            foreach (var site in finding.Sites.Take(3))
                text.AppendLine($"     at {Short(site.Method)}" + (site.IlOffset is int offset ? $" IL_{offset:x4}" : "") +
                    (site.Source is null ? "" : $" ({site.Source})"));
            if (finding.Sites.Count > 3) text.AppendLine($"     and {Count(finding.Sites.Count - 3, "more site", "more sites")}");
            var chains = finding.Entries.SelectMany(r => r.Chains).Select(c => string.Join(" -> ", c.Select(Short))).Distinct().ToArray();
            foreach (var chain in chains.Take(3)) text.AppendLine("     via " + chain);
            if (chains.Length > 3) text.AppendLine($"     and {Count(chains.Length - 3, "more call chain", "more call chains")}");
        }
        text.AppendLine("Report: " + CliPaths.Display(outputPath));
        text.AppendLine(Disclaimer);
        return text.ToString();
    }

    // `Type::Method(parameters)` without the return type or namespaces, for readable chains.
    static string Short(string signature) =>
        Regex.Replace(signature[(signature.IndexOf(' ') + 1)..], @"\b(?:[A-Za-z_]\w*\.)+(?=[A-Za-z_])", "");
}
