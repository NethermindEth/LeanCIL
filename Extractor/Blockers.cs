using System.Security.Cryptography;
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
        "[--import-interface-sha256 Lib=hex]...";
    // Manifest keys that carry the import options, in the order `extract` names them.
    static readonly (string Key, string Option)[] ImportKeys =
    [
        ("imports", "--import"), ("importImplementations", "--import-implementation"),
        ("importSha256", "--import-sha256"), ("importInterfaceSha256", "--import-interface-sha256")
    ];
    const string Disclaimer = "Admission only: admitted entries are extractable under their profile; nothing here is proved.";

    /// <summary>A blocker belongs to the defining module and MethodDef, even on a specialized call.</summary>
    internal sealed record Site(string Method, int? IlOffset, string? Instruction, string Message,
        ModuleDefinition Module, int MethodToken)
    {
        internal bool UnreadableSymbols { get; init; }
    }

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
    sealed record Selection(int MethodToken, string? DocumentationId, string ProfileSha256);

    sealed record Outcome(string? Signature, string? Profile, string Status, string? Method, string? Reason,
        int? ReachableMethods, List<Finding> Findings)
    {
        internal Selection? Selected { get; init; }
        internal string[] TypeArguments { get; init; } = [];
        /// <summary>The full names of the extracted methods, each defined from its decoder.</summary>
        internal string[] DecodedMethods { get; init; } = [];
        internal IReadOnlyList<Throws.Folded> FoldedThrows { get; init; } = [];
    }

    // Compiler-generated names and nested constructed types need more than the XML formatter can express.
    static string? SourceId(MethodDefinition method)
    {
        static bool Supported(TypeReference type) => type switch
        {
            GenericInstanceType generic => generic.ElementType.DeclaringType is null &&
                generic.GenericArguments.All(Supported),
            FunctionPointerType => false,
            TypeSpecification wrapper => Supported(wrapper.ElementType),
            _ => true
        };
        var includesReturnType = method.Name is "op_Implicit" or "op_Explicit";
        if (method.CallingConvention == MethodCallingConvention.VarArg ||
            method.Name.Contains('<') || method.DeclaringType.FullName.Contains('<') ||
            method.Name == "op_CheckedExplicit" || !method.Parameters.All(p => Supported(p.ParameterType)) ||
            (includesReturnType && !Supported(method.ReturnType))) return null;
        try { return ExceptionLint.DocumentationId(method); }
        catch (InvalidDataException) { return null; }
    }

    // Compare all definitions on a selected type, including overloads absent from the manifest.
    sealed class SourceMethods(ModuleDefinition module)
    {
        readonly HashSet<string> ambiguousTypes = module.GetTypes()
            .GroupBy(type => type.FullName.Replace('/', '.'), StringComparer.Ordinal)
            .Where(group => group.Skip(1).Any()).Select(group => group.Key).ToHashSet(StringComparer.Ordinal);
        readonly Dictionary<TypeDefinition, Dictionary<MethodDefinition, string>> byType = [];

        internal Selection Identify(MethodDefinition method, string digest)
        {
            var definition = MethodSpecialization.Definition(method);
            var type = definition.DeclaringType;
            if (!byType.TryGetValue(type, out var ids))
            {
                ids = ambiguousTypes.Contains(type.FullName.Replace('/', '.')) ? [] : type.Methods
                    .GroupBy(SourceId).Where(group => group.Key is not null && !group.Skip(1).Any())
                    .ToDictionary(group => group.Single(), group => group.Key!);
                byType.Add(type, ids);
            }
            return new(definition.MetadataToken.ToInt32(), ids.GetValueOrDefault(definition), digest);
        }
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
        List<string> referencePaths = [];
        ImportOptions imports = new();
        for (var index = 0; index < args.Length; index++)
        {
            switch (args[index])
            {
                case "--assume-contracts":
                    throw new ArgumentException("blockers does not take --assume-contracts.");
                case var option when ImportOptions.Names(option): imports.Add(option, Option(args, ref index)); break;
                case "--manifest" when manifestPath is null: manifestPath = Option(args, ref index); break;
                case "--output" when outputPath is null: outputPath = Option(args, ref index); break;
                case "--assembly" when expectedAssembly is null: expectedAssembly = Option(args, ref index); break;
                case "--reference": referencePaths.Add(Path.GetFullPath(Option(args, ref index))); break;
                case var option when option.StartsWith("--", StringComparison.Ordinal):
                    throw new ArgumentException($"Unknown or duplicate option: {option}\n{Usage}");
                default:
                    if (assemblyPath is not null) throw new ArgumentException(Usage);
                    assemblyPath = args[index];
                    break;
            }
        }
        if (assemblyPath is null || manifestPath is null) throw new ArgumentException(Usage);
        assemblyPath = Path.GetFullPath(assemblyPath);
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

        // The batch reads and hashes the image, PDB and extractor once.
        using var batch = new Program.ExtractionBatch(preloadSymbols: false);
        var image = batch.ReadAssembly(assemblyPath);
        image.ValidateSignatures();
        using (var probe = ModuleDefinition.ReadModule(new MemoryStream(image.Bytes)))
            if (probe.Assembly is null) throw new InvalidDataException("Input must contain assembly metadata.");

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
        var sourceMethods = new SourceMethods(module);
        var profileDigests = new Dictionary<string, string>(StringComparer.Ordinal);
        var resolvedProfiles = new Dictionary<string, FeatureProfile>(StringComparer.Ordinal);
        var identity = pinned.SelectedPin.Identity;
        var mvid = module.Mvid;
        using var sourcesByModule = new BlockerSymbols();
        sourcesByModule.Add(module, assemblyPath, batch);
        foreach (var reference in pinned.References)
            sourcesByModule.Add(reference.Module, reference.Path, batch);
        // Confirm admission with the same symbol reader and symbol emission as standalone extraction.
        var (origin, symbolFailure) = sourcesByModule.ReadForExtraction(module, assemblyPath);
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
            if (!profileDigests.TryGetValue(profileName, out var digest))
            {
                try
                {
                    var selected = FeatureProfile.Select(profileName.StartsWith('@')
                        ? "@" + Path.GetFullPath(profileName[1..], manifestDirectory) : profileName);
                    var bytes = JsonSerializer.SerializeToUtf8Bytes(selected);
                    digest = Convert.ToHexStringLower(SHA256.HashData(bytes));
                    profileDigests.Add(profileName, digest);
                    resolvedProfiles.TryAdd(digest, selected);
                }
                catch (Exception error)
                {
                    outcomes.Add(NotChecked("Profile: " + error.Message));
                    continue;
                }
            }
            var profile = resolvedProfiles[digest];

            var blocked = new List<MetadataValidation.Blocked>();
            var admission = new EntryExtraction(pinned, assemblyPath, origin);
            MethodDefinition[] methods;
            try
            {
                List<ImportResolution.Source> sources = [];
                imports.AddSources(sources, pinned, assemblyPath, module, discover: true);
                using var resolution = new ImportResolution(sources);
                using var enumMetadata = EnumTypes.BeginScope();
                methods = MetadataValidation.Validate(module, expectedAssembly ?? identity, signature, profile,
                    initializedTypes, blocked, resolution, typeArguments,
                    type => resolution.ValidateByref(type, profile), admission.Rewrites);
            }
            catch (Exception error)
            {
                // Only selection, profile, assumption, import and assembly checks throw once blockers are collected.
                outcomes.Add(NotChecked(error.Message));
                continue;
            }
            finally { admission.RestoreOperands(); }
            // `admitted` means exactly that `extract` succeeds, so an entry without blockers is extracted.
            if (blocked.Count == 0)
            {
                var refusal = symbolFailure ?? Extract(batch, assemblyPath, signature, profileName, profile,
                    expectedAssembly, typeArguments, initializedTypes, references, imports, admission);
                if (refusal is not null) blocked.Add(Rejection(methods[0], refusal));
            }
            var entryMethod = blocked.Count == 0 ? methods[0] : blocked[0].Chain[0];
            var selection = sourceMethods.Identify(entryMethod, digest);
            if (blocked.Count == 0)
            {
                var decoded = admission.DecodedMethods ?? throw new InvalidDataException("Missing extraction result");
                outcomes.Add(new(signature, profileName, "admitted", entryMethod.FullName, null, methods.Length, [])
                {
                    Selected = selection, TypeArguments = typeArguments, DecodedMethods = decoded,
                    FoldedThrows = admission.FoldedThrows
                });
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
                if (site.UnreadableSymbols && chain[^1] != site.Method) chain = [.. chain, site.Method];
                finding.Add(site, chain[0], profileName, chain);
                if (knownFindings.Add(finding)) entryFindings.Add(finding);
            }
            outcomes.Add(new(signature, profileName, "blocked", entryMethod.FullName, null, null, entryFindings)
                { Selected = selection, TypeArguments = typeArguments });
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
            assemblyPath,
            assemblyIdentity = identity,
            mvid,
            assemblySha256 = image.Hash,
            extractorSha256 = batch.ExtractorHash,
            resolvedProfiles,
            symbols = origin switch
            {
                null => "none", "embedded" => "embedded portable PDB", _ => "portable PDB " + origin
            },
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
                methodToken = o.Selected?.MethodToken, documentationId = o.Selected?.DocumentationId,
                profileSha256 = o.Selected?.ProfileSha256,
                reachableMethods = o.ReachableMethods,
                decodedMethods = o.DecodedMethods,
                foldedThrows = o.FoldedThrows.Select(site => new
                {
                    method = site.Method, ilOffset = site.Offset, constructor = site.Constructor,
                    alwaysReadsResource = site.AlwaysReadsResource
                }),
                blockers = o.Findings.Select(f => f.Id)
            }),
            methods = methodTable,
            blockers = ordered.Select(f => new
            {
                id = f.Id, construct = f.Construct,
                sites = f.Sites.Select(sourcesByModule.Report),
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
        Console.Write(Summary(identity, outcomes, ordered, outputPath, sourcesByModule));
        return 0;
    }

    /// <summary>An extraction failure names the method that owns its instruction. Without an owner, an
    /// IL offset in the message cannot be attributed to the entry.</summary>
    internal static MetadataValidation.Blocked Rejection(MethodDefinition entry, Exception error)
    {
        if (error is GenericEvidence.UndecodedInstruction undecoded)
            return new(undecoded.Method, undecoded.Refusal.At, error, [entry]);
        if (error.Data[typeof(GenericEvidence.UnboundOperand)] is GenericEvidence.UnboundOperand operand)
            return new(operand.Method, operand.At, error, [entry]);
        return new(entry, null, error, [entry], MessageInMethod: false);
    }

    /// <summary>The construct a diagnostic reports: its first line without its site, so every occurrence of
    /// one construct shares one blocker.</summary>
    internal static string Construct(string message) =>
        SiteLabel.Replace(message.Split('\n')[0], "");

    /// <summary>The report site of a blocker, at its instruction or at the IL offset its message names.</summary>
    internal static Site SiteOf(MetadataValidation.Blocked failure)
    {
        var message = failure.Error.Message;
        if (Symbols.Failure(failure.Error) is { } diagnostic)
        {
            var owner = diagnostic.Method ?? MethodSpecialization.Definition(failure.Method);
            return new(owner.FullName, null, null, message, owner.Module, owner.MetadataToken.ToInt32())
                { UnreadableSymbols = true };
        }
        int? offset = failure.At?.Offset ?? (failure.MessageInMethod ? Symbols.InstructionOffset(message) : null);
        var definition = MethodSpecialization.Definition(failure.Method);
        return new(failure.Method.FullName, offset, failure.At?.ToString(), message,
            definition.Module, definition.MetadataToken.ToInt32());
    }

    [GeneratedRegex(@"\bIL_[0-9a-f]{4,}: ")]
    private static partial Regex SiteLabel { get; }

    /// <summary>One manifest entry borrows the report's pinned modules until its operands are restored.</summary>
    internal sealed class EntryExtraction(PinnedAssemblies pins, string assemblyPath, string? symbols)
    {
        internal string? Symbols => symbols;
        internal string[]? DecodedMethods { get; set; }
        internal List<Throws.Folded> FoldedThrows { get; } = [];
        internal List<(Mono.Cecil.Cil.Instruction Instruction, object Operand)> Rewrites { get; } = [];

        internal PinnedAssemblies RequirePins(string command, string path, string hash,
            IReadOnlyList<PinnedAssemblies.Source> references)
        {
            var sameReferences = references.Select(source => source.Path)
                .SequenceEqual(pins.References.Select(reference => reference.Path));
            if (command != "extract" || pins != PinnedAssemblies.Active || path != assemblyPath ||
                pins.SelectedPin.Sha256 != hash || !sameReferences)
                throw new InvalidDataException("Blocker extraction does not match the manifest's pinned assemblies.");
            return pins;
        }

        internal void RestoreOperands()
        {
            for (var index = Rewrites.Count - 1; index >= 0; index--)
                Rewrites[index].Instruction.Operand = Rewrites[index].Operand;
            Rewrites.Clear();
        }
    }

    // Run the ordinary extraction even if validation found no blockers.
    static Exception? Extract(Program.ExtractionBatch batch, string assemblyPath, string signature, string profileName,
        FeatureProfile resolved, string? expectedAssembly, string[] typeArguments,
        IEnumerable<string> initializedTypes, IEnumerable<string> references, ImportOptions imports,
        EntryExtraction admission)
    {
        var output = Path.Combine(Path.GetTempPath(), "leancil-blockers-" + Guid.NewGuid().ToString("N"));
        try
        {
            // Extract from the resolved snapshot. The consumer may replace a profile file during the batch.
            if (profileName.StartsWith('@'))
            {
                Directory.CreateDirectory(output);
                var snapshot = Path.Combine(output, "profile.json");
                File.WriteAllBytes(snapshot, JsonSerializer.SerializeToUtf8Bytes(resolved, JsonSerializerOptions.Web));
                profileName = "@" + snapshot;
            }
            Program.RunQuietly(["extract", assemblyPath, signature, output, profileName,
                .. expectedAssembly is null ? Array.Empty<string>() : ["--assembly", expectedAssembly],
                .. typeArguments.SelectMany(argument => new[] { "--type-argument", argument }),
                .. initializedTypes.SelectMany(type => new[] { "--assume-initialized", type }),
                .. references.SelectMany(path => new[] { "--reference", path }), .. imports.Arguments()], batch,
                admission);
            return null;
        }
        catch (Exception error) { return error; }
        finally
        {
            admission.RestoreOperands();
            if (Directory.Exists(output)) Directory.Delete(output, recursive: true);
        }
    }

    static string Summary(string identity, List<Outcome> outcomes, Finding[] findings, string outputPath,
        BlockerSymbols sources)
    {
        const int examples = 3;
        static string Line(string text) => text.Split('\n')[0];
        static string Profile(string? profile) => profile is null ? "no profile" : profile.StartsWith('@') ? "@" + Path.GetFileName(profile[1..]) : profile;
        static string Count(int count, string one, string many) => $"{count} {(count == 1 ? one : many)}";
        // Many call chains traverse the same methods. Strip namespaces once per distinct signature.
        var names = new Dictionary<string, string>(StringComparer.Ordinal);
        string Display(string signature) =>
            names.TryGetValue(signature, out var name) ? name : names[signature] = Short(signature);

        var text = new StringBuilder();
        text.AppendLine($"Admission of {Count(outcomes.Count, "entry", "entries")} in {identity}: " +
            $"{outcomes.Count(o => o.Status == "admitted")} admitted, {outcomes.Count(o => o.Status == "blocked")} blocked, " +
            $"{outcomes.Count(o => o.Status == "notChecked")} not checked");
        foreach (var outcome in outcomes)
            text.AppendLine($"  {outcome.Status switch { "admitted" => "admitted   ", "blocked" => "blocked    ", _ => "not checked" }} " +
                $"{(outcome.Method is { } method ? Display(method) : outcome.Signature ?? "(no signature)")}" +
                (outcome.Method is not null || outcome.TypeArguments.Length == 0 ? "" :
                    $"<{string.Join(", ", outcome.TypeArguments.Select(Display))}>") +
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
            foreach (var site in finding.Sites.Take(examples))
                text.AppendLine($"     at {Display(site.Method)}" +
                    (site.IlOffset is int offset ? $" IL_{offset:x4}" : "") +
                    (sources.Display(site) is { } location ? $" ({location})" : ""));
            if (finding.Sites.Count > examples)
                text.AppendLine($"     and {Count(finding.Sites.Count - examples, "more site", "more sites")}");
            var chains = finding.Entries.SelectMany(entry => entry.Chains)
                .Select(chain => string.Join(" -> ", chain.Select(Display))).Distinct(StringComparer.Ordinal);
            var count = 0;
            foreach (var chain in chains)
                if (++count <= examples) text.AppendLine("     via " + chain);
            if (count > examples)
                text.AppendLine($"     and {Count(count - examples, "more call chain", "more call chains")}");
        }
        text.AppendLine("Report: " + CliPaths.Display(outputPath));
        text.AppendLine(Disclaimer);
        return text.ToString();
    }

    [GeneratedRegex(@"\b(?:[A-Za-z_]\w*\.)+(?=[A-Za-z_])")]
    private static partial Regex TypeQualifier { get; }

    // `Type::Method(parameters)` without the return type or namespaces, for readable chains.
    static string Short(string signature) => TypeQualifier.Replace(signature[(signature.IndexOf(' ') + 1)..], "");
}
