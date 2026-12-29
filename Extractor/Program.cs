using System.Security.Cryptography;
using System.Text;
using System.Text.Json;
using Mono.Cecil;

namespace Nethermind.LeanCIL;

internal static partial class Program
{
    const string ListUsage = "Usage: leancil list assembly.dll";

    const string ExtractUsage =
        "Usage: leancil extract assembly.dll '[return-type ]Type::Method(parameter-types)' output-directory " +
        "[profile|@profile.json] [--assembly 'assembly name or full identity'] [--type-argument System.UInt64]... " +
        "[--assume-initialized Namespace.Type]... [--reference Lib.dll]... [--import Lib.leancil.contracts]... " +
        "[--external-effects manifest.json] " +
        "[--import-implementation Lib=path]... [--import-sha256 Lib=hex]... [--import-interface-sha256 Lib=hex]... " +
        "[--assume-interface-contract 'Type::Member(parameter-types)=Module.contract']... " +
        "[--assume-interface-effect 'Type::Member(parameter-types)']... " +
        "[--assume-interface-source Module=path.lean]... " +
        "[--assume-contracts assumed.json]";

    const string CheckUsage =
        "Usage: leancil check output-directory [--assembly-path assembly.dll] " +
        "[--external-effects manifest.json] " +
        "[--assembly 'assembly name or full identity'] [--type-argument System.UInt64]... " +
        "[--assume-initialized Namespace.Type]... [--import Lib.leancil.contracts]... " +
        "[--import-implementation Lib=path]... [--import-sha256 Lib=hex]... [--import-interface-sha256 Lib=hex]... " +
        "[--assume-contracts assumed.json] [--format json]\n" +
        "       leancil check assembly.dll '[return-type ]Type::Method(parameter-types)' output-directory " +
        "[profile|@profile.json] [--assembly 'assembly name or full identity'] [--type-argument System.UInt64]... " +
        "[--assume-initialized Namespace.Type]... [--import Lib.leancil.contracts]... " +
        "[--import-implementation Lib=path]... [--import-sha256 Lib=hex]... [--import-interface-sha256 Lib=hex]... " +
        "[--assume-contracts assumed.json] [--format json]";

    static string FormatUsageEntry(string usage)
    {
        var body = usage.StartsWith("Usage: ", StringComparison.Ordinal) ? usage["Usage: ".Length..] : usage;
        return string.Join("\n", body.Split('\n').Select((line, index) =>
            index == 0 || line.StartsWith("       ", StringComparison.Ordinal) ? line : "       " + line));
    }

    static readonly string Usage = "Usage: " + string.Join("\n       ", new[]
    {
        ListUsage,
        TemplateEmitter.Usage,
        ExceptionLint.Usage,
        ExtractUsage,
        global::Program.ContractExportUsage,
        global::Program.WorkspaceUsage,
        global::Program.WatchUsage,
        Blockers.Usage,
        CheckUsage,
        ProofOutline.Usage,
        global::Program.VerifyUsage,
        ProofInspection.Usage,
        global::Program.BatchUsage,
        global::Program.GatesUsage,
        global::Program.BindingsUsage,
        global::Program.LibraryAuditUsage,
        ImportResolver.Usage,
        "leancil --version"
    }.Select(FormatUsageEntry));

    internal static int CheckExtraction(string output) => Main(["check", output]);

    /// <summary>Runs <c>extract</c> or <c>check</c> in this process without printing its report;
    /// a rejection throws instead of returning an exit code.
    /// </summary>
    internal static Sha256Digest? RunQuietly(string[] args, ExtractionBatch? batch = null,
        Blockers.EntryExtraction? admission = null)
    {
        if (args is not ["extract" or "check", ..]) throw new ArgumentException(Usage);
        Sha256Digest? accepted = null;
        Run(args, batch, report: TextWriter.Null, rethrow: true, admission: admission,
            checkedManifest: digest => accepted = digest);
        return accepted;
    }

    /// <summary>
    /// Extracts `output` again from the settings its manifest records (assembly path, entry, profile, assumptions,
    /// references and imports), as <c>extract</c> with those arguments would; a rejection throws.
    /// </summary>
    internal static void ExtractRecorded(string output) =>
        Run(["check", output], report: TextWriter.Null, rethrow: true, refresh: true);

    static int Main(string[] args)
    {
        // Lean statements and messages are Unicode; a legacy console code page would print `?`.
        Console.OutputEncoding = new UTF8Encoding(false);
        return Run(args);
    }

    static int Run(string[] args, ExtractionBatch? batch = null,
        Action<TemplateEmitter.Variant>? checkedTemplate = null, TextWriter? report = null, bool rethrow = false,
        Action<ProofOutline.Extraction>? inspect = null, bool refresh = false,
        Blockers.EntryExtraction? admission = null, Action<Sha256Digest>? checkedManifest = null,
        bool gateInput = false)
    {
        report ??= Console.Out;
        if (args.Length == 0 || args is ["--help"] or ["-h"])
        {
            Console.WriteLine(Usage);
            return 0;
        }
        if (args is ["--version"])
        {
            Console.Write(global::Program.VersionReport());
            return 0;
        }

        // Extraction is deterministic and never loads or executes the input assembly.
        var stage = "arguments";
        try
        {
            if (args[0] == "generated-extraction-batch")
            {
                stage = "extraction batch";
                return RunExtractionBatch(args[1..]);
            }
            if (args[0] == "resolve-imports")
            {
                stage = "import resolution";
                return ImportResolver.Run(args[1..]);
            }
            if (args[0] == "workspace")
            {
                stage = "editor workspace";
                global::Program.CreateProofWorkspace(args[1..]);
                return 0;
            }
            if (args[0] == "watch")
            {
                stage = "proof watch";
                return global::Program.Watch(args[1..]);
            }
            if (args[0] == "new-proof")
            {
                stage = "proof outline";
                ProofOutline.Run(args[1..], ReadChecked);
                return 0;
            }
            if (args[0] == "templates")
            {
                stage = "template generation";
                TemplateEmitter.Run(args[1..], ReadTemplate);
                return 0;
            }
            if (args[0] == "list")
            {
                if (args.Length != 2)
                    throw new ArgumentException(ListUsage);
                stage = "assembly loading";
                using var listing = ModuleDefinition.ReadModule(new MemoryStream(File.ReadAllBytes(args[1])));
                var signatures = listing.GetTypes().SelectMany(type => type.Methods)
                    .Select(method => method.FullName).Order(StringComparer.Ordinal).ToArray();
                Console.WriteLine($"Methods in {listing.Assembly?.Name.FullName ?? listing.Name} ({signatures.Length}):");
                foreach (var signature in signatures)
                    Console.WriteLine(signature);
                Console.WriteLine("Discovery only: listing does not establish support. Use extract to validate the method and its reachable dependencies.");
                return 0;
            }
            if (args[0] == "lint-exceptions")
            {
                stage = "exception documentation lint";
                return ExceptionLint.Run(args[1..]);
            }
            if (args[0] == "blockers")
            {
                stage = "admission report";
                return Blockers.Run(args[1..]);
            }
            if (args[0] == "export-contracts")
            {
                stage = "contract export";
                global::Program.ExportContracts(args[1..]);
                return 0;
            }
            if (args[0] == "verify-batch")
            {
                stage = "proof selection";
                return global::Program.VerifyBatch(args[1..]);
            }
            if (args[0] == "bindings")
            {
                stage = "binding generation";
                return global::Program.RunBindings(args[1..]);
            }
            if (args[0] == "gates")
            {
                stage = "proof selection";
                return global::Program.RunGates(args[1..]);
            }
            if (args[0] == "audit-library")
            {
                stage = "library audit";
                return global::Program.AuditLibrary(args[1..]);
            }
            if (args[0] == "verify")
            {
                global::Program.VerifyArtifacts(args[1..]);
                return 0;
            }
            if (args[0] == "obligations")
                return ProofInspection.Run(args[1..]);
            if (args[0] is not ("extract" or "check"))
                throw new ArgumentException(Usage);
            var positional = new List<string>();
            string? expectedAssembly = null;
            string? assemblyOverride = null;
            ImportOptions importOptions = new();
            string? externalEffectsPath = null;
            CallAssumptions interfaceAssumptions = new();
            List<string> entryTypeArguments = [];
            List<string> referencePaths = [];
            var initializedTypes = new SortedSet<string>(StringComparer.Ordinal);
            var jsonResult = false;
            for (var index = 1; index < args.Length; index++)
            {
                if (args[index] == "--external-effects")
                {
                    if (externalEffectsPath != null || ++index == args.Length ||
                        string.IsNullOrWhiteSpace(args[index]) ||
                        args[index].StartsWith("--", StringComparison.Ordinal))
                        throw new ArgumentException("--external-effects requires one explicit manifest.");
                    externalEffectsPath = Path.GetFullPath(args[index]);
                }
                else if (ImportOptions.Names(args[index]))
                {
                    string option = args[index];
                    if (++index == args.Length) throw new ArgumentException(option + " requires a value.");
                    importOptions.Add(option, args[index]);
                }
                else if (CallAssumptions.Names(args[index]))
                {
                    string option = args[index];
                    if (++index == args.Length) throw new ArgumentException(option + " requires a value.");
                    interfaceAssumptions.Add(option, args[index]);
                }
                else if (args[index] == "--type-argument")
                {
                    if (++index == args.Length || string.IsNullOrWhiteSpace(args[index]) || args[index].StartsWith("--", StringComparison.Ordinal))
                        throw new ArgumentException("--type-argument requires a closed full type name.");
                    entryTypeArguments.Add(args[index]);
                }
                else if (args[index] == "--reference")
                {
                    if (++index == args.Length || string.IsNullOrWhiteSpace(args[index]) || args[index].StartsWith("--", StringComparison.Ordinal))
                        throw new ArgumentException("--reference requires a DLL path.");
                    referencePaths.Add(Path.GetFullPath(args[index]));
                }
                else if (args[index] == "--assume-initialized")
                {
                    if (++index == args.Length || string.IsNullOrWhiteSpace(args[index]) || args[index].StartsWith("--", StringComparison.Ordinal))
                        throw new ArgumentException("--assume-initialized requires a fully qualified type name.");
                    if (!initializedTypes.Add(args[index]))
                        throw new ArgumentException("Duplicate initialization assumption: " + args[index]);
                }
                else if (args[index] == "--assembly")
                {
                    if (expectedAssembly is not null)
                        throw new ArgumentException("Duplicate --assembly option.");
                    if (++index == args.Length || string.IsNullOrWhiteSpace(args[index]) || args[index].StartsWith("--", StringComparison.Ordinal))
                        throw new ArgumentException("--assembly requires an assembly name or full identity.");
                    expectedAssembly = args[index];
                }
                else if (args[index] == "--assembly-path")
                {
                    if (assemblyOverride is not null)
                        throw new ArgumentException("Duplicate --assembly-path option.");
                    if (++index == args.Length || string.IsNullOrWhiteSpace(args[index]) || args[index].StartsWith("--", StringComparison.Ordinal))
                        throw new ArgumentException("--assembly-path requires a DLL path.");
                    assemblyOverride = args[index];
                }
                else if (args[index] == "--format" && args[0] == "check")
                {
                    if (jsonResult || ++index == args.Length || args[index] != "json")
                        throw new ArgumentException("check accepts --format json once.");
                    jsonResult = true;
                    report = TextWriter.Null;
                }
                else if (args[index].StartsWith("--", StringComparison.Ordinal))
                    throw new ArgumentException($"Unknown option: {args[index]}\n{Usage}");
                else
                    positional.Add(args[index]);
            }
            var recordedCheck = args[0] == "check" && positional.Count == 1;
            if ((!recordedCheck && positional.Count is < 3 or > 4) || (assemblyOverride is not null && !recordedCheck))
                throw new ArgumentException(args[0] == "check" ? CheckUsage : ExtractUsage);

            var output = Path.GetFullPath(recordedCheck ? positional[0] : positional[2]);
            var identityPath = Path.Combine(output, "identity.json");
            stage = "extraction integrity";
            byte[]? identityBytes = args[0] == "check" ? File.ReadAllBytes(identityPath) : null;
            JsonElement? recorded = identityBytes is null ? null :
                JsonSerializer.Deserialize<JsonElement>(identityBytes);
            if (recorded is { } assumptions && assumptions.TryGetProperty("initializedTypes", out var recordedTypes))
            {
                var names = recordedTypes.Deserialize<string[]>() ?? throw new InvalidDataException("Missing initialization assumptions.");
                if (initializedTypes.Count > 0 && !initializedTypes.SetEquals(names))
                    throw new InvalidDataException("Initialization assumptions differ from the recorded extraction.");
                initializedTypes.UnionWith(names);
            }
            if (recorded is { } existing && existing.GetProperty("schema").GetInt32() != 5)
                throw new InvalidDataException("Unsupported extraction manifest schema; run leancil extract again.");
            if (recorded is { } previousEffects &&
                previousEffects.TryGetProperty("externalEffects", out JsonElement savedEffects) &&
                savedEffects.ValueKind != JsonValueKind.Null)
            {
                string saved = Path.GetFullPath(savedEffects.GetProperty("path").GetString()!, output);
                if (externalEffectsPath != null && externalEffectsPath != saved)
                    throw new InvalidDataException("External-effects selection differs from recorded extraction.");
                externalEffectsPath = saved;
            }
            else if (recorded is not null && externalEffectsPath != null)
                throw new InvalidDataException("Cannot add external effects to an existing extraction.");
            if (externalEffectsPath is not null) interfaceAssumptions.AddEffects(externalEffectsPath);
            CallAssumptions.EffectInput? externalEffects = interfaceAssumptions.Effects;
            if (recorded is { } recordedEffects && externalEffects != null &&
                recordedEffects.GetProperty("externalEffects").GetProperty("sha256").GetString() !=
                    externalEffects.Sha256)
                throw new InvalidDataException("External-effects manifest changed since extraction.");
            var assemblyPath = recordedCheck
                ? assemblyOverride ?? Path.GetFullPath(recorded!.Value.GetProperty("assemblyPath").GetString()!, output)
                : positional[0];
            string entry = recordedCheck ? (recorded!.Value.TryGetProperty("entryDefinition", out JsonElement definition) ?
                definition.GetString()! : recorded.Value.GetProperty("entry").GetString()!) : positional[1];
            if (recorded is { } priorSelection && priorSelection.TryGetProperty("entryTypeArguments", out JsonElement savedArguments))
            {
                string[] saved = savedArguments.Deserialize<string[]>() ?? throw new InvalidDataException("Missing closed entry arguments.");
                if (entryTypeArguments.Count > 0 && !entryTypeArguments.SequenceEqual(saved, StringComparer.Ordinal))
                    throw new InvalidDataException("Closed entry arguments differ from the recorded extraction.");
                entryTypeArguments = saved.ToList();
            }
            FeatureProfile profile = recordedCheck
                ? recorded!.Value.GetProperty("profile").Deserialize<FeatureProfile>() ?? throw new InvalidDataException("Missing execution profile")
                : FeatureProfile.Select(positional.Count == 4 ? positional[3] : "scalar");
            stage = "assembly loading";
            var assemblySnapshot = batch?.ReadAssembly(assemblyPath);
            byte[] assembly = assemblySnapshot?.Bytes ?? File.ReadAllBytes(assemblyPath);
            stage = "metadata and CIL validation";
            string Hash(byte[] bytes) => Convert.ToHexString(SHA256.HashData(bytes)).ToLowerInvariant();
            var assemblyHash = assemblySnapshot?.Hash ?? Hash(assembly);
            assemblySnapshot ??= new(assembly, assemblyHash);
            assemblySnapshot.ValidateSignatures();
            List<PinnedAssemblies.Source> referenceSources = [];
            JsonElement[] recordedReferences = recorded is { } pinnedGraph &&
                pinnedGraph.TryGetProperty("references", out JsonElement pinnedRecords)
                    ? [.. pinnedRecords.EnumerateArray()] : [];
            if (recorded is not null && referencePaths.Count > 0)
                throw new ArgumentException(
                    "check replays the recorded --reference assemblies; do not pass them again.");
            foreach (JsonElement pin in recordedReferences)
                referenceSources.Add(new(
                    global::Program.ExtractionIdentity.Resolve(output, pin.GetProperty("path").GetString()!),
                    pin.GetProperty("sha256").GetString()!));
            referenceSources.AddRange(referencePaths.Select(path => new PinnedAssemblies.Source(path)));
            using var owned = admission is null
                ? new PinnedAssemblies(assemblySnapshot, referenceSources, batch) : null;
            var pinned = owned ?? admission!.RequirePins(args[0], assemblyPath, assemblyHash, referenceSources);
            ModuleDefinition module = pinned.Selected;
            foreach ((JsonElement record, var reference) in recordedReferences.Zip(pinned.References))
                if (record.GetProperty("assemblyIdentity").GetString() != reference.Pin.Identity ||
                    record.GetProperty("mvid").GetGuid() != reference.Pin.Mvid)
                    throw new InvalidDataException("Stale or mismatched verification artifact: referenced assembly " +
                        $"{CliPaths.Display(reference.Path)} is not the recorded " +
                        $"{record.GetProperty("assemblyIdentity").GetString()}.");
            string? symbolNotice = null;
            var symbols = admission is null
                ? Symbols.Read(module, assemblyPath, out symbolNotice, batch is null ? null : batch.ReadPdb)
                : admission.Symbols;
            var assemblyIdentity = module.Assembly?.Name.FullName ?? throw new InvalidDataException("Input must contain assembly metadata.");
            stage = "contract import validation";
            List<ImportResolution.Source> importSources = [];
            if (recorded is { } recordedGraph && recordedGraph.TryGetProperty("importGraph", out JsonElement graphNodes))
                foreach (JsonElement node in graphNodes.EnumerateArray())
                {
                    string name = AssemblyNameReference.Parse(node.GetProperty("assemblyIdentity").GetString()!).Name;
                    string sidecar = global::Program.ExtractionIdentity.Resolve(output, node.GetProperty("sidecarPath").GetString()!);
                    string implementation = importOptions.Implementations.GetValueOrDefault(name) ??
                        global::Program.ExtractionIdentity.Resolve(output, node.GetProperty("implementationPath").GetString()!);
                    string expected = importOptions.Sha256.GetValueOrDefault(name) ??
                        node.GetProperty("implementationSha256").GetString()!;
                    string expectedInterface = importOptions.InterfaceSha256.GetValueOrDefault(name) ??
                        (node.TryGetProperty("expectedInterfaceDigest", out JsonElement pinnedInterface) ? pinnedInterface.GetString()! :
                            throw new InvalidDataException("Import graph has no independent interface digest; extract again with --import-interface-sha256."));
                    importSources.Add(new(sidecar, Path.GetFullPath(implementation), expected, expectedInterface));
                }
            if (recorded is { } recordedImports && recordedImports.TryGetProperty("imports", out JsonElement importRecords))
                foreach (JsonElement binding in importRecords.EnumerateArray())
                {
                    // An assumed method of an extracted assembly is replayed from the recorded contracts file.
                    if (binding.TryGetProperty("local", out _)) continue;
                    string sidecar = global::Program.ExtractionIdentity.Resolve(output, binding.GetProperty("sidecarPath").GetString()!);
                    if (importSources.Any(source => source.SidecarPath == sidecar)) continue;
                    string name = AssemblyNameReference.Parse(binding.GetProperty("identity").GetString()!.Split("::", 2)[0]).Name;
                    string implementation = importOptions.Implementations.GetValueOrDefault(name) ??
                        global::Program.ExtractionIdentity.Resolve(output, binding.GetProperty("implementationPath").GetString()!);
                    string expected = importOptions.Sha256.GetValueOrDefault(name) ??
                        binding.GetProperty("implementationSha256").GetString()!;
                    string expectedInterface = importOptions.InterfaceSha256.GetValueOrDefault(name) ??
                        (binding.TryGetProperty("interfaceDigest", out JsonElement pinnedInterface) ? pinnedInterface.GetString()! :
                            throw new InvalidDataException("Import extraction has no independent interface digest; extract again with --import-interface-sha256."));
                    importSources.Add(new(sidecar, Path.GetFullPath(implementation), expected, expectedInterface));
                }
            // check replays only the recorded import graph; sidecars appearing after extraction are outside it.
            importOptions.AddSources(importSources, pinned, assemblyPath, module, discover: recorded is null);
            if (recorded is { } recordedAssumptions &&
                recordedAssumptions.TryGetProperty("callAssumptions", out JsonElement assumed))
            {
                if (interfaceAssumptions.Contracts.Count + interfaceAssumptions.Sources.Count +
                    interfaceAssumptions.InterfaceEffects.Count > 0)
                    throw new ArgumentException("check replays the recorded call assumptions; do not pass them again.");
                foreach (JsonElement contract in assumed.GetProperty("contracts").EnumerateArray())
                    interfaceAssumptions.Add(CallAssumptions.ContractOption,
                        contract.GetProperty("member").GetString() + "=" +
                        contract.GetProperty("contractConstant").GetString());
                foreach (JsonElement contractSource in assumed.GetProperty("sources").EnumerateArray())
                    interfaceAssumptions.Add(CallAssumptions.SourceOption,
                        contractSource.GetProperty("module").GetString() + "=" +
                        global::Program.ExtractionIdentity.Resolve(output,
                            contractSource.GetProperty("path").GetString()!));
                foreach (JsonElement effect in assumed.GetProperty("interfaceEffects").EnumerateArray())
                    interfaceAssumptions.Add(CallAssumptions.EffectOption, effect.GetString()!);
            }
            interfaceAssumptions.Validate();
            using ImportResolution imports = new(importSources) { Assumptions = interfaceAssumptions };
            using var interfaceScope = interfaceAssumptions.Activate(pinned);
            string? assumedPath = importOptions.AssumedContracts;
            JsonElement? recordedAssumed = recorded is { } recordedFile &&
                recordedFile.TryGetProperty("assumedContractsFile", out JsonElement file) ? file : null;
            if (recordedAssumed is { } priorFile)
            {
                string priorPath = global::Program.ExtractionIdentity.Resolve(output,
                    priorFile.GetProperty("path").GetString()!);
                if (assumedPath is not null && assumedPath != priorPath)
                    throw new InvalidDataException("The assumed contracts file differs from the recorded extraction.");
                assumedPath = priorPath;
            }
            else if (recorded is not null && assumedPath is not null)
                throw new InvalidDataException("The recorded extraction assumes no contracts.");
            AssumedContracts? assumedContracts = assumedPath is null ? null : AssumedContracts.Read(assumedPath,
                [(module, Path.GetFullPath(assemblyPath), assemblyHash),
                    .. pinned.References.Select(reference =>
                        (reference.Module, reference.Path, reference.Pin.Sha256))]);
            if (assumedContracts is not null) imports.Assume(assumedContracts);
            using var enumMetadata = EnumTypes.BeginScope();
            stage = "metadata and CIL validation";
            var callSites = new ResolvedCallSites();
            List<InitializationAssumption> ownInitialization = [];
            MethodDefinition[] methods = MetadataValidation.Validate(module, expectedAssembly ?? assemblyIdentity,
                entry, profile, initializedTypes, imports: imports, typeArguments: entryTypeArguments.ToArray(),
                importedByref: type => imports.ValidateByref(type, profile), rewrites: admission?.Rewrites,
                callSites: callSites, assumptions: ownInitialization);
            foreach (var node in imports.Nodes)
                if (pinned.References.Any(reference => reference.Pin.Identity == node.AssemblyIdentity))
                    throw new InvalidDataException(
                        "An assembly cannot be both a typed import and an extracted reference: " +
                        node.AssemblyIdentity);
            StaticIdentityRecord[] staticIdentities = LeanEmitter.StaticIdentities(methods, profile);
            imports.ValidateStatics(staticIdentities);
            var extractorHash = batch?.ExtractorHash ?? Hash(File.ReadAllBytes(typeof(LeanEmitter).Assembly.Location));
            if (recorded is { } prior && !refresh)
            {
                stage = "extraction integrity";
                if (prior.GetProperty("assemblySha256").GetString() != assemblyHash)
                    throw new InvalidDataException($"Stale or mismatched verification artifact: assembly has changed since extraction.\n  Assembly: {CliPaths.Display(assemblyPath)}");
                if (prior.GetProperty("extractorSha256").GetString() != extractorHash)
                    throw new InvalidDataException("Stale or mismatched verification artifact: extractor has changed since extraction.");
            }
            stage = "metadata and CIL validation";
            LeanEmitter.Emission emitted = LeanEmitter.Emit(methods, profile, pinned, callSites, imports,
                staticIdentities, collectOutlines: inspect is not null,
                templateInputs: checkedTemplate is not null, compareOriginal: gateInput,
                foldedThrows: admission?.FoldedThrows);
            string source = emitted.Source;
            var loadedValues = methods.SelectMany(m => Reachability.Analyze(m, profile)).Where(StaticValues.IsLoad)
                .Select(i => StaticValues.Resolve((FieldReference)i.Operand, module, profile.Architecture)).ToArray();
            var staticValues = StaticValues.DisplayNames(loadedValues, module);
            var opaqueStaticValues = StaticValues.DisplayNames(loadedValues.Where(value => value.Opaque), module);
            var staticArrays = new SortedSet<string>(loadedValues.Where(value => value.ArrayElement is not null)
                .Select(value => value.Field.FullName), StringComparer.Ordinal);
            if (initializedTypes.Count > 0)
                source += $"""

                    -- Caller assumption: these types completed initialization successfully before invocation.
                    def Extracted.initializedTypes : List String := {IdentityText.QuoteList(initializedTypes)}

                    """;
            var initializationAssumptions = InitializationAssumption.Normalize(
                ownInitialization.Concat(imports.InitializationAssumptions()));
            if (initializationAssumptions.Length > 0)
                source += "\n-- Named runtime premises inherited from this assembly and its contract imports.\n" +
                    "def Extracted.initializationAssumptions : List (String × String) := " +
                    InitializationAssumption.Lean(initializationAssumptions) + "\n";
            if (staticValues.Count > 0)
                source += $"""
                    -- Caller assumption: these fields keep the values their static constructors stored.
                    def Extracted.staticValues : List String := {IdentityText.QuoteList(staticValues)}

                    """;
            if (opaqueStaticValues.Count > 0)
                source += $"""
                    -- Not computed by extraction: loads read the caller's static binding.
                    def Extracted.opaqueStaticValues : List String := {IdentityText.QuoteList(opaqueStaticValues)}

                    """;
            SortedDictionary<string, string> importModules = imports.InterfaceModules();
            if (imports.HasContractImports)
                importModules.Add("ExtractedImports", imports.EmitImports(methods.Length));
            SortedDictionary<string, string> importModuleHashes = new(importModules.ToDictionary(pair => pair.Key,
                pair => Hash(Encoding.UTF8.GetBytes(pair.Value))), StringComparer.Ordinal);
            var manifestRecord = new
            {
                schema = 5,
                externalEffects = externalEffects == null ? null : new {
                    path = Path.GetRelativePath(output, externalEffects.Path).Replace('\\', '/'),
                    sha256 = externalEffects.Sha256,
                    boundary = "Effect interpretations are consumer-supplied; " +
                        "ordinary execution does not invoke them."
                },
                imports = imports.Bindings.Select(binding => JsonSerializer.SerializeToElement(binding with
                {
                    ImplementationPath = Path.GetRelativePath(output, binding.ImplementationPath).Replace('\\', '/'),
                    SidecarPath = Path.GetRelativePath(output, binding.SidecarPath).Replace('\\', '/')
                }, ContractInterface.Json)),
                importGraph = imports.Nodes.Select(node => JsonSerializer.SerializeToElement(node with
                {
                    SidecarPath = Path.GetRelativePath(output, node.SidecarPath).Replace('\\', '/'),
                    ImplementationPath = Path.GetRelativePath(output, node.ImplementationPath).Replace('\\', '/')
                }, ContractInterface.Json)),
                assumedCalls = imports.AssumedBindings.Select(binding =>
                    JsonSerializer.SerializeToElement(binding.Describe(imports.Bindings.Count),
                        ContractInterface.Json)),
                callAssumptions = JsonSerializer.SerializeToElement(
                    interfaceAssumptions.DescribeInputs(output), ContractInterface.Json),
                importModules = importModuleHashes,
                assemblyPath = recorded?.GetProperty("assemblyPath").GetString()
                    ?? Path.GetRelativePath(output, Path.GetFullPath(assemblyPath)).Replace('\\', '/'),
                assemblyIdentity = module.Assembly.Name.FullName, mvid = module.Mvid,
                assemblySha256 = assemblyHash,
                references = pinned.References.Select(reference => new
                {
                    path = Path.GetRelativePath(output, reference.Path).Replace('\\', '/'),
                    assemblyIdentity = reference.Pin.Identity, mvid = reference.Pin.Mvid, sha256 = reference.Pin.Sha256
                }),
                entry = methods[0].FullName,
                entryDefinition = MethodSpecialization.Definition(methods[0]).FullName, entryTypeArguments,
                layoutIdentities = emitted.LayoutIdentities, profile, initializedTypes,
                initializationAssumptions = JsonSerializer.SerializeToElement(initializationAssumptions, ContractInterface.Json),
                staticValues,
                opaqueStaticValues,
                staticIdentities = staticIdentities.Select(identity => JsonSerializer.SerializeToElement(identity, ContractInterface.Json)),
                generatedSha256 = Hash(Encoding.UTF8.GetBytes(source)),
                extractorSha256 = extractorHash,
                // Where each body sits in the image is recorded here, outside the Lean evidence, for the strict audit.
                // A method's assembly is its pin index: 0 the selected assembly, k its k-th reference.
                methods = methods.Select(m => new { signature = m.FullName, assembly = pinned.Index(m.Module),
                    token = m.MetadataToken.ToInt32(),
                    bodyAddress = ((MethodDefinition)pinned.Original(m.Module).LookupToken(m.MetadataToken)).RVA,
                    specialization = MethodSpecialization.Source(m),
                    locals = m.Body.Variables.Select(v => v.VariableType.FullName),
                    instructions = m.Body.Instructions.Select(i => i.ToString()) }),
                layouts = module.GetTypes().Where(t => t.IsValueType && t.IsExplicitLayout && t.Fields.Any(f => !f.IsStatic))
                    .Select(t => new { name = t.FullName, size = t.ClassSize,
                        fields = t.Fields.Where(f => !f.IsStatic).Select(f => new { name = f.Name, offset = f.Offset, type = f.FieldType.FullName }) })
            };
            JsonSerializerOptions indented = new() { WriteIndented = true };
            string manifest;
            if (assumedContracts is null) manifest = JsonSerializer.Serialize(manifestRecord, indented);
            else
            {
                // Recorded only when given, so every other extraction keeps its manifest bytes.
                var node = JsonSerializer.SerializeToNode(manifestRecord)!.AsObject();
                node["assumedContractsFile"] = new System.Text.Json.Nodes.JsonObject
                {
                    ["path"] = Path.GetRelativePath(output, assumedContracts.Path).Replace('\\', '/'),
                    ["sha256"] = assumedContracts.Sha256,
                    ["entryContract"] = assumedContracts.Find(methods[0])?.Entry.contract,
                    ["handlerFree"] = methods.All(method => !method.Body.HasExceptionHandlers),
                    ["modules"] = new System.Text.Json.Nodes.JsonArray(
                        [.. assumedContracts.Modules.Keys.Select(name => (System.Text.Json.Nodes.JsonNode)name)])
                };
                manifest = node.ToJsonString(indented);
            }
            string leanPath = Path.Combine(output, "Extracted.lean");
            string symbolPath = Path.Combine(output, "Symbols.lean");
            string? symbolSource = symbols is null ? null : Symbols.Emit(methods, symbols);
            if (args[0] == "check" && !refresh)
            {
                stage = "extraction integrity";
                if (File.ReadAllText(leanPath) != source)
                    throw new InvalidDataException($"Stale or mismatched verification artifact: {CliPaths.Display(leanPath)} differs from regenerated CIL.");
                foreach ((string name, string content) in importModules)
                    if (File.ReadAllText(Path.Combine(output, name.Replace('.', Path.DirectorySeparatorChar) + ".lean")) != content)
                        throw new InvalidDataException("Stale or mismatched contract interface source: " + name);
                if (!identityBytes.AsSpan().SequenceEqual(Encoding.UTF8.GetBytes(manifest)))
                    throw new InvalidDataException($"Stale or mismatched verification artifact: {CliPaths.Display(identityPath)} differs from regenerated assembly, extractor or configuration metadata.");
                if (symbolSource is not null && File.Exists(symbolPath) && File.ReadAllText(symbolPath) != symbolSource)
                    throw new InvalidDataException($"Stale or mismatched verification artifact: {CliPaths.Display(symbolPath)} differs from the regenerated PDB names and locations.\n  Assembly: {CliPaths.Display(assemblyPath)}\n  Method: {methods[0].FullName}");
                report.WriteLine("Valid: extraction artifacts match the assembly and recorded settings.");
                report.WriteLine($"  Assembly: {assemblyIdentity}");
                report.WriteLine($"  DLL: {CliPaths.Display(assemblyPath)}");
                report.WriteLine($"  Entry: {methods[0].FullName}");
                report.WriteLine($"  Profile: {profile.Name} ({profile.Architecture}, {profile.NativeWidth}-bit, {(profile.LittleEndian ? "little" : "big")}-endian)");
                report.WriteLine($"  Reachable methods: {methods.Length}");
                report.WriteLine($"  CIL: {CliPaths.Display(leanPath)}");
                report.WriteLine($"  Manifest: {CliPaths.Display(identityPath)}");
                report.WriteLine("  Matched: assembly identity and SHA-256, extractor SHA-256, configuration, metadata and regenerated CIL.");
                if (File.Exists(symbolPath))
                    report.WriteLine(symbolSource is null ? "  Symbols: not checked (no matching PDB)" : "  Symbols: matched the PDB");
            }
            else
            {
                Directory.CreateDirectory(output);
                File.WriteAllText(leanPath, source, new UTF8Encoding(false));
                File.WriteAllText(identityPath, manifest, new UTF8Encoding(false));
                foreach ((string name, string content) in importModules)
                {
                    string path = Path.Combine(output, name.Replace('.', Path.DirectorySeparatorChar) + ".lean");
                    Directory.CreateDirectory(Path.GetDirectoryName(path)!);
                    File.WriteAllText(path, content, new UTF8Encoding(false));
                }
                // Symbols from an earlier build must not outlive its PDB.
                if (symbolSource is null) File.Delete(symbolPath);
                else File.WriteAllText(symbolPath, symbolSource, new UTF8Encoding(false));
                report.WriteLine($"Extracted {methods.Length} reachable method{(methods.Length == 1 ? "" : "s")} into {CliPaths.Display(leanPath)}");
            }
            if (symbolNotice is not null) report.WriteLine("  " + symbolNotice);
            foreach (var name in initializedTypes)
                report.WriteLine($"  Caller assumption: {name} initialization completed successfully before invocation.");
            foreach (var assumption in initializationAssumptions.Except(ownInitialization))
                report.WriteLine($"  Imported caller assumption: {assumption.AssemblyIdentity}::{assumption.TypeName} " +
                    "initialization completed successfully before invocation.");
            foreach (var name in staticValues)
                report.WriteLine(staticArrays.Contains(name)
                    ? $"  Caller assumption: {name} keeps the array its static constructor stored, " +
                        "with unchanged elements."
                    : $"  Caller assumption: {name} keeps the value its static constructor stored.");
            foreach (var binding in imports.Bindings.Where(binding => binding.Local is not null))
                report.WriteLine($"  Assumed method contract: {binding.Identity} satisfies " +
                    $"{binding.ContractConstant}. {AssumedContract.LocalObligation(binding.Local!.Dispatched)} " +
                    binding.CertificationAssumption);
            foreach (var binding in imports.SummaryBindings)
                report.WriteLine($"  Assumed interface contract: every implementation of {binding.Identity} satisfies " +
                    $"{binding.ContractConstant}; no implementation, certification or deployment check discharges " +
                    "it. Each call's result and effect are assumed determined by the receiver, the arguments and the " +
                    "modelled memory.");
            foreach (string identity in imports.EffectIdentities)
                report.WriteLine($"  Effect interpretation: {identity}; the consumer supplies its " +
                    "runtime model. This does not discharge a summary or prove runtime correspondence.");
            foreach (var name in opaqueStaticValues)
                report.WriteLine($"  Unknown static value: {name} is not computed; " +
                    "loads read the caller's static binding.");
            if (checkedTemplate is not null)
            {
                var frames = gateInput ? emitted.Templates : global::Program.TemplateVectorFrames(source, emitted.Templates);
                string[] declarations = [];
                if (emitted.ImageRows > 0)
                {
                    var image = global::Program.ImageRowTemplates(emitted.TemplateInputs, frames.Length,
                        emitted.ImageRows);
                    (frames, declarations) = ([.. frames, .. image.Rows], image.Declarations);
                }
                checkedTemplate(new(output, assemblyHash, profile, frames)
                {
                    DecoderInputs = emitted.TemplateInputs, ImageRows = emitted.ImageRows, Declarations = declarations
                });
            }
            if (admission is not null) admission.DecodedMethods = [.. methods.Select(method => method.FullName)];
            if (args[0] == "check" && !refresh)
            {
                inspect?.Invoke(new(methods, emitted.Outlines, emitted.Views,
                    emitted.ClassFields.ToDictionary(access => (access.Method, access.Pc), access => access.Operation),
                    profile.Architecture, emitted.Layouts));
                var digest = Sha256Digest.Of(identityBytes);
                checkedManifest?.Invoke(digest);
                if (jsonResult)
                    Console.WriteLine(JsonSerializer.Serialize(new { identitySha256 = digest.ToString() }));
            }
        }
        catch (Exception exception)
        {
            if (rethrow) throw;
            if (exception is CliFailure { Reported: true }) return 1;
            CliDiagnostics.Write(exception, stage,
                args[0] is "check" or "verify" or "audit-library");
            return 1;
        }
        return 0;
    }

    // Outline only an extraction the ordinary check has matched, while its methods are still loaded.
    static void ReadChecked(string directory, Action<ProofOutline.Extraction> outline)
    {
        Run(["check", directory], report: TextWriter.Null, rethrow: true, inspect: outline);
    }

    // Capture only after the ordinary check has matched every extraction artifact.
    static TemplateEmitter.Variant ReadTemplate(string directory) => ReadDecoderInput(directory, gateInput: false);

    internal static TemplateEmitter.Variant ReadDecoderInput(string directory, bool gateInput)
    {
        TemplateEmitter.Variant? variant = null;
        if (Run(["check", directory], checkedTemplate: value => variant = value,
            report: gateInput ? TextWriter.Null : null, gateInput: gateInput) != 0 || variant is null)
            throw new InvalidDataException("Template input failed exact extraction checking: " + directory);
        return variant;
    }
}
