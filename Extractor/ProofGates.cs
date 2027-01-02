using System.Text;
using System.Text.Json;
using System.Text.Json.Nodes;
using System.Text.Json.Serialization;
using System.Text.RegularExpressions;
using System.Xml;
using System.Xml.Linq;
using LeanCIL;
using Mono.Cecil;
using Nethermind.LeanCIL;
using Pe = System.Reflection.PortableExecutable;
using Srm = System.Reflection.Metadata;

partial class Program
{
    sealed record GateProject(string path, string assembly, Dictionary<string, string>? properties = null);
    internal sealed record GateBuild(string project, Dictionary<string, string>? properties = null);
    sealed record GateTemplate(string path, Dictionary<string, TemplateValue>? values = null);
    sealed record GateTemplateUse(string template, Dictionary<string, TemplateValue>? values = null);
    internal sealed record GateRefutation(string theorem, string? proof = null, string? template = null,
        Dictionary<string, TemplateValue>? values = null);
    internal sealed record GateVariant(string name, string expect, string? assembly = null, GateBuild? build = null,
        string[]? profiles = null, JsonElement? proof = null, string? theorem = null,
        string[]? initializedTypes = null, string? program = null, string? programOf = null,
        GateRefutation? refutation = null, string? statement = null);
    sealed record ProofGateEntry(string name, string method, string[] profiles, string proof, string theorem,
        string? assembly = null, GateBuild? build = null, GateVariant[]? variants = null,
        string[]? initializedTypes = null, string[]? typeArguments = null, string[]? imports = null,
        Dictionary<string, string>? importImplementations = null, Dictionary<string, string>? importSha256 = null,
        Dictionary<string, string>? importInterfaceSha256 = null,
        string[]? interfaceContracts = null, string[]? interfaceSources = null,
        string? assumptions = null, string[]? references = null, ContractPin? expectedContract = null);
    sealed record GateDefaults(string? assembly = null, GateBuild? build = null, string[]? initializedTypes = null,
        string[]? typeArguments = null, string[]? imports = null,
        Dictionary<string, string>? importImplementations = null, Dictionary<string, string>? importSha256 = null,
        Dictionary<string, string>? importInterfaceSha256 = null,
        string[]? interfaceContracts = null, string[]? interfaceSources = null,
        string? assumptions = null, string[]? references = null);
    sealed record GateSelectionRules(string[]? all = null, string[]? ignore = null);
    sealed record GateManifest(int schema, string proofRoot, string outputRoot, ProofGateEntry[] gates,
        Dictionary<string, GateProject>? projects = null, string? generatedRoot = null,
        Dictionary<string, GateTemplate>? templates = null, Dictionary<string, string>? profiles = null,
        GateDefaults? defaults = null, GateSelectionRules? selection = null, string[]? catalogs = null);

    static readonly JsonSerializerOptions GateManifestJson =
        new() { UnmappedMemberHandling = JsonUnmappedMemberHandling.Disallow };

    /// <summary>A catalog names the output DLL. A direct project gate asks MSBuild for it at build time.</summary>
    sealed record GateBuildPlan(string Project, string? AssemblyName, SortedDictionary<string, string> Properties,
        string Directory, string? Framework = null);

    /// <summary>
    /// A proof the tool writes to `Path` from `Template` and its `Values` before anything reads the consumer
    /// sources; a template that cannot be instantiated fails its row at `Stage`.
    /// </summary>
    sealed record GateGenerated(string Template, Dictionary<string, TemplateValue> Values, string Path, string Stage);

    /// <summary>The outcome of the refutation a `rejected` variant gives, checked against its extraction.</summary>
    sealed record GateRefutationResult(string proof, string theorem, string status, string stage, string? error,
        string[]? axioms,
        [property: JsonIgnore(Condition = JsonIgnoreCondition.WhenWritingNull)]
        FailureReports.Report? failure = null);

    /// <summary>The implementation and complete runtime profile that a proof or counterexample checked.</summary>
    sealed record GateCandidate(string entry, string assemblySha256, string identitySha256, JsonElement profile);

    /// <summary>
    /// One variant under one profile, named by `id`, `gate/profile/variant`. `status` is the variant's verdict; the
    /// fields from `proof` to `elapsedSeconds` describe its proof, or the stage that failed before its proof was
    /// checked.
    /// </summary>
    sealed record GateResult(string id, string output, string proof, string theorem, string expect, string status,
        string stage, string? error, string[]? axioms, string? libraryBuild, FailureReports.Report? failure,
        double elapsedSeconds, string gate, string profile, string variant, string? build, string? extraction,
        string? program, GateRefutationResult? refutation, GateStatement? statement,
        [property: JsonIgnore(Condition = JsonIgnoreCondition.WhenWritingNull)] GateContract[]? assumes = null,
        [property: JsonIgnore(Condition = JsonIgnoreCondition.WhenWritingNull)] GateContract? proves = null,
        [property: JsonIgnore(Condition = JsonIgnoreCondition.WhenWritingNull)] ContractPin? expectedContract = null,
        [property: JsonIgnore(Condition = JsonIgnoreCondition.WhenWritingNull)] WitnessAudit? nonVacuity = null,
        [property: JsonIgnore(Condition = JsonIgnoreCondition.WhenWritingNull)]
        GateImportAssurance? importAssurance = null,
        [property: JsonIgnore(Condition = JsonIgnoreCondition.WhenWritingNull)] GateCandidate? candidate = null)
    {
        /// <summary>
        /// What the run established about the method. A checked counterexample passes a rejection expectation,
        /// while a failed proof alone establishes no counterexample. Recompute after composing plan groups.
        /// </summary>
        public string outcome => status switch
        {
            "verified" or VerifiedAssuming or VerifiedComposed or "checked" or "unchanged" => status,
            "rejected" when refutation?.status == "verified" && statement?.status == "same" => "refuted",
            "failed" when failure?.kind == FailureReports.UnsupportedExtraction => "unsupported",
            "failed" when expect == "verified" && stage is "proof checking" or "open goals" &&
                failure?.kind is FailureReports.UnsolvedGoal or FailureReports.ElaborationError => "unproved",
            _ => "error"
        };
    }

    [JsonConverter(typeof(JsonStringEnumConverter<ContractKind>))]
    enum ContractKind
    {
        [JsonStringEnumMemberName("method")] Method,
        [JsonStringEnumMemberName("outcome")] Outcome
    }

    /// <summary>
    /// A method is identified by its image digest and MethodDef token. A caller also pins every image the
    /// callee may have used, including references. The contract closure names trusted declarations, so its
    /// digest is meaningful only under the same library and toolchain key.
    /// </summary>
    sealed record GateContract(string identity, string implementationSha256, int token, string profile,
        string contract, ContractKind kind, string assumptionsSha256, string modulesDigest, string profileDigest,
        string libraryKey, string closureDigest, string[] pins, bool dispatched = false);

    /// <summary>
    /// The results of one run: the digest of the manifest and catalogs that defined the rows, the consumer's
    /// `git rev-parse HEAD` or null, and one result per selected row in manifest order.
    /// </summary>
    sealed record GateResults(string manifest, string? revision, GateResult[] rows);

    /// <summary>
    /// How a variant's verified statement relates to production's `T`, both as the theorem audits print them:
    /// `same` when the kernel accepts the variant's theorem at `T`, or its refutation at the counterexample predicate
    /// of the contract whose `Holds` `T` states, with `T`'s arguments; `different` when
    /// it does not; `unavailable` when there was nothing to compare; `independent` when the manifest says so.
    /// </summary>
    sealed record GateStatement(string status, string? production, string? variant);

    /// <summary>A job of a plan: its row ids in manifest order and their estimated seconds.</summary>
    sealed record GatePlanGroup(string id, string[] rows, double cost);

    /// <summary>The row filters, changed paths, group count and explicit project target of a plan.</summary>
    sealed record GatePlanSelection(string? method, string? profile, string[] only, string[] changed, int count,
        [property: JsonIgnore(Condition = JsonIgnoreCondition.WhenWritingNull)] string? framework = null);

    /// <summary>
    /// A partition of the selected rows into jobs. Every row of one gate and profile is in one group, and the
    /// plan names the manifest digest and revision the results of its groups must carry.
    /// </summary>
    sealed record GatePlan(string manifest, string? revision, GatePlanSelection selection, string[] selected,
        GatePlanGroup[] groups);

    const string StatementIdentityStage = "statement identity";

    /// <summary>The status of a certifying row whose proof holds only under contracts assumed without proof.</summary>
    const string VerifiedAssuming = "verified-assuming";

    /// <summary>
    /// The status of a certifying row whose every assumed contract another row of the same results proves of the
    /// same method, implementation and profile, with no cycle.
    /// </summary>
    const string VerifiedComposed = "verified-composed";

    /// <summary>One variant of a gate under one profile, and the first stage at which it failed.</summary>
    sealed class GateRow
    {
        internal required string Gate, Profile, Variant, Expect, Output, Proof, Theorem;
        internal required string? Assembly, ExpectedProgram, ProgramOf, RefutationProof, RefutationTheorem, Statement;
        internal required GateBuildPlan? Build;
        internal required ContractPin? Pin;
        internal required GateGenerated[] Generated;
        internal required string[]? InitializedTypes, TypeArguments;
        internal required string Method, ExtractionProfile;
        /// <summary>The gate's contract imports as `extract` arguments, with paths resolved.</summary>
        internal required string[] Imports;
        /// <summary>Changes to named sidecars, implementations or interface sources select this row.</summary>
        internal required string[] ImportFiles;
        /// <summary>Absolute paths of the referenced assemblies available to this extraction.</summary>
        internal required string[] References;
        internal required string[] Inputs;
        internal GateRow? ProgramBase;
        internal GeneratedExtraction? Extraction;
        internal string? BuildStatus, ExtractionStatus, ProgramStatus, Stage, Error;
        internal string[]? UnsupportedRequest;
        internal bool Failed => Error is not null;
        internal string Name => $"{Gate}/{Profile}/{Variant}";

        /// <summary>Whether the statement this row verifies must be production's, or its negation.</summary>
        internal bool ComparesStatement => Variant != "production" && Expect != "unchanged" && Statement is null;

        internal void Fail(string stage, string error)
        {
            if (Error is not null) return;
            (Stage, Error) = (stage, error);
        }
    }

    /// <summary>
    /// A loaded manifest: its rows in manifest order with paths resolved, its catalogs, the digest of the manifest
    /// and catalog files, and the `selection` prefixes as full paths.
    /// </summary>
    sealed record LoadedGates(string Path, string Directory, string ProofRoot, string OutputRoot, List<GateRow> Rows,
        string Digest, string[] All, string[] Ignore);

    /// <summary>The options of `gates` after the manifest or project path.</summary>
    sealed class GateOptions
    {
        internal string? Method, Profile, Plan, RequireResults, Proof, Theorem, Framework;
        internal (string Plan, string Group)? PlanGroup;
        internal readonly List<string> Only = [], Costs = [], Verification = [];
        internal HashSet<string> Changed = null!;
        internal BatchOptions Batch = null!;
        internal int? PlanCount;
    }

    internal const string GatesUsage = "Usage: leancil gates manifest.json [--method name] [--profile name] " +
        "[--only id-prefix]... [--changed path]... [--check] [--fresh] [--rebuild-library] [--trace] " +
        "[--parallel count] [--results results.json] [--format text|json]\n" +
        "       leancil gates manifest.json --plan count [--costs results.json]... [selection options] " +
        "[--format text|json]\n" +
        "       leancil gates manifest.json --plan-group plan.json group [verification options]\n" +
        "       leancil gates manifest.json --require-results directory --plan plan.json [--format text|json]\n" +
        "       leancil gates project.csproj [--framework net11.0] --method signature --proof file.lean " +
        "--theorem name [verification options] [--format text|json]\n" +
        "       leancil gates project.csproj [--framework net11.0] [catalog options for declared LeanCILProof items]";

    const string SupportedProjectFramework = "net11.0";

    // Build settings the tool owns, so a manifest cannot point two builds at one output.
    static readonly HashSet<string> ReservedBuildProperties = new(StringComparer.OrdinalIgnoreCase)
    {
        "BaseOutputPath", "BaseIntermediateOutputPath", "MSBuildProjectExtensionsPath", "OutputPath",
        "IntermediateOutputPath", "OutDir"
    };

    static readonly StringComparer GatePathComparer =
        OperatingSystem.IsWindows() ? StringComparer.OrdinalIgnoreCase : StringComparer.Ordinal;

    /// <summary>
    /// Builds, extracts and verifies an explicit catalog of gates and their variants, plans the selected rows
    /// into balanced jobs, runs one job of a plan, or checks that the results of every job passed. A `rejected`
    /// variant passes only when production's statement is a contract's `Holds`, its refutation verifies at that
    /// contract's counterexample predicate with the same arguments, and its proof fails at proof checking; a
    /// certifying variant's theorem must verify at production's statement.
    /// </summary>
    internal static int RunGates(string[] args)
    {
        if (args.Length == 0 || args[0].StartsWith("--", StringComparison.Ordinal))
            throw new ArgumentException(GatesUsage);
        var options = ParseGateOptions(args);
        var path = Path.GetFullPath(args[0]);
        var project = Path.GetExtension(path).Equals(".csproj", StringComparison.OrdinalIgnoreCase);
        var direct = options.Proof is not null || options.Theorem is not null;
        if (project && direct) return RunProjectGate(path, options);
        if (!project && (direct || options.Framework is not null))
            throw new ArgumentException("--proof, --theorem and --framework require a C# project path (.csproj).");

        var planPath = options.PlanGroup?.Plan ?? (options.RequireResults is null ? null : options.Plan);
        var plan = planPath is null ? null : ReadGatePlan(planPath);
        if (!project && plan?.selection.framework is not null)
            throw new InvalidDataException("A plan with a target framework requires a C# project.");
        if (project) options.Framework = DeclaredFramework(options.Framework, plan);
        var gates = project ? LoadProjectProofs(path, options.Framework)
            : LoadGates(path, materialize: options.RequireResults is null);
        if (plan is not null && plan.manifest != gates.Digest)
            throw new InvalidDataException($"The plan was made for manifest {plan.manifest}, but the manifest and " +
                $"its catalogs are now {gates.Digest}.");
        if (options.RequireResults is not null) return RequireGateResults(gates, options, plan!);
        var selected = options.PlanGroup is { } group ? PlannedRows(gates, plan!, group.Group)
            : SelectGates(gates, options);
        if (selected is null)
        {
            if (options.PlanCount is null)
                throw new ArgumentException(options.Changed.Count > 0 ? "No gates depend on the changed paths."
                    : "No gates match the requested selection.");
            return PrintGatePlan(gates, options, []);
        }
        return options.PlanCount is null ? RunGateRows(gates, selected, options.Batch)
            : PrintGatePlan(gates, options, selected);
    }

    /// <summary>Parses the options of `gates`, rejecting combinations that one mode does not use.</summary>
    static GateOptions ParseGateOptions(string[] args)
    {
        var options = new GateOptions { Changed = new(GatePathComparer) };
        for (var index = 1; index < args.Length; index++)
        {
            var option = args[index];
            if (option is "--check" or "--fresh" or "--rebuild-library" or "--trace")
            {
                options.Verification.Add(option);
                continue;
            }
            string Value() => ++index < args.Length && !args[index].StartsWith("--", StringComparison.Ordinal)
                ? args[index] : throw new ArgumentException("Missing value for " + option);
            switch (option)
            {
                case "--method" when options.Method is null: options.Method = Value(); break;
                case "--proof" when options.Proof is null: options.Proof = Value(); break;
                case "--theorem" when options.Theorem is null: options.Theorem = Value(); break;
                case "--framework" when options.Framework is null: options.Framework = Value(); break;
                case "--profile" when options.Profile is null: options.Profile = Value(); break;
                case "--only": options.Only.Add(Value()); break;
                case "--changed": options.Changed.Add(Path.GetFullPath(Value())); break;
                case "--costs": options.Costs.Add(Path.GetFullPath(Value())); break;
                case "--plan" when options.Plan is null: options.Plan = Value(); break;
                case "--plan-group" when options.PlanGroup is null:
                    options.PlanGroup = (Path.GetFullPath(Value()), Value());
                    break;
                case "--require-results" when options.RequireResults is null:
                    options.RequireResults = Path.GetFullPath(Value());
                    break;
                case "--parallel" or "--results" or "--format":
                    options.Verification.AddRange([option, Value()]);
                    break;
                default: throw new ArgumentException("Unknown or duplicate option: " + option);
            }
        }
        options.Batch = ParseBatchOptions([.. options.Verification]);
        var selects = options.Method is not null || options.Profile is not null || options.Only.Count > 0 ||
            options.Changed.Count > 0;
        var verifies = options.Verification.Any(option => option is not ("--format" or "text" or "json"));
        if (options.RequireResults is not null)
        {
            if (options.Plan is null || selects || verifies || options.PlanGroup is not null || options.Costs.Count > 0)
                throw new ArgumentException("--require-results needs --plan plan.json and accepts --format " +
                    "and a matching project --framework.");
            options.Plan = Path.GetFullPath(options.Plan);
        }
        else if (options.Plan is not null)
        {
            if (!int.TryParse(options.Plan, out var count) || count < 1)
                throw new ArgumentException("--plan takes a positive group count, or a plan file with " +
                    "--require-results.");
            if (verifies || options.PlanGroup is not null)
                throw new ArgumentException("--plan selects and plans only; it takes no verification options.");
            options.PlanCount = count;
        }
        else if (options.Costs.Count > 0) throw new ArgumentException("--costs needs --plan.");
        if (options.PlanGroup is not null && selects)
            throw new ArgumentException("--plan-group runs the rows of its group; it takes no selection options.");
        return options;
    }

    /// <summary>Build the SDK project's Release target once for its scalar production rows.</summary>
    static GateBuildPlan ProjectBuild(string project, string output, string? framework) =>
        new(project, null, new(StringComparer.OrdinalIgnoreCase) { ["Configuration"] = "Release" },
            Path.Combine(output, "build"), framework);

    /// <summary>One scalar production row verified in the package containing the selected proof.</summary>
    static int RunProjectGate(string project, GateOptions options)
    {
        if (string.IsNullOrWhiteSpace(options.Method) || string.IsNullOrWhiteSpace(options.Proof) ||
            string.IsNullOrWhiteSpace(options.Theorem))
            throw new ArgumentException("A project gate requires --method, --proof and --theorem.");
        if (options.Framework is not null && string.IsNullOrWhiteSpace(options.Framework))
            throw new ArgumentException("--framework requires a target framework name.");
        if (options.Profile is not null || options.Only.Count != 0 || options.Changed.Count != 0 ||
            options.Plan is not null || options.PlanGroup is not null || options.RequireResults is not null)
            throw new ArgumentException("Profile selection, row filters and planning require a gate manifest.");
        var directory = Path.GetDirectoryName(project)!;
        var output = Path.Combine(directory, ".work", "leancil", Path.GetFileName(project));
        var production = Path.Combine(output, "production");
        if (!File.Exists(project))
        {
            ClearGateReports(production);
            throw new ArgumentException("Project not found: " + CliPaths.Display(project));
        }
        var proof = Path.GetFullPath(options.Proof);
        if (Path.GetExtension(proof) != ".lean" || Directory.Exists(proof))
            throw new ArgumentException("--proof requires a .lean source file.");
        var package = FindProofPackage(proof) ??
            throw new ArgumentException("Select a proof in a Lake package with lakefile.toml or lakefile.lean.");
        var build = ProjectBuild(project, output, options.Framework);
        const string profile = "scalar";
        var row = new GateRow
        {
            Gate = "method", Profile = profile, ExtractionProfile = profile, Variant = "production",
            Method = options.Method, Proof = Within(package, proof), Theorem = options.Theorem,
            Expect = "verified", Output = production, Build = build, Assembly = null,
            InitializedTypes = null, TypeArguments = null, Pin = null, ExpectedProgram = null, ProgramOf = null,
            Statement = null, RefutationProof = null, RefutationTheorem = null, Generated = [],
            Imports = [], ImportFiles = [], References = [], Inputs = []
        };
        var digest = ContentKey(JsonSerializer.Serialize(new
            { project, row.Method, row.Proof, row.Theorem, profile, options.Framework }));
        var gates = new LoadedGates(project, directory, package, output, [row], digest, [], []);
        return RunGateRows(gates, gates.Rows, options.Batch);
    }

    /// <summary>A single handwritten proof declared directly in an unconditional project item group.</summary>
    static ProofGateEntry ProjectProof(XElement item, XElement root, string directory)
    {
        if (item.Name != "LeanCILProof" || item.Parent is not { } group || group.Name != "ItemGroup" ||
            group.Parent != root || group.Attributes().Any(attribute => attribute.Name != "Label") ||
            item.HasElements || !string.IsNullOrWhiteSpace(item.Value) ||
            item.Attributes().Any(attribute => attribute.Name.Namespace != XNamespace.None ||
                attribute.Name.LocalName is not ("Include" or "Name" or "Method" or "Theorem")))
            throw new InvalidDataException("Expected an unconditional LeanCILProof item with only Include, " +
                "Name, Method and Theorem attributes in a top-level unconditional ItemGroup.");

        string Literal(string name)
        {
            var value = item.Attribute(name)?.Value;
            if (string.IsNullOrWhiteSpace(value) || value != value.Trim() || value.Contains("$(") ||
                value.Contains("@(") || value.IndexOfAny(['%', ';', '*', '?']) >= 0 || value.Any(char.IsControl))
                throw new InvalidDataException("Expected one literal LeanCILProof " + name + " value.");
            return value;
        }

        var include = Literal("Include");
        CheckRelativeDirectory("LeanCILProof Include", include);
        if (Path.GetExtension(include) != ".lean" || include.Split('/').Any(part =>
            part != part.Trim() || part.EndsWith('.') || ExcludedConsumerDirectory(part)))
            throw new InvalidDataException("LeanCILProof Include must name a .lean source in the project.");
        var proof = Within(directory, include);
        if (!File.Exists(proof) || Path.GetRelativePath(directory, proof).Replace('\\', '/') != include)
            throw new InvalidDataException("Missing or linked LeanCILProof source: " + include);
        return new(Literal("Name"), Literal("Method"), ["scalar"], proof, Literal("Theorem"));
    }

    /// <summary>The target recorded for every worker. Only a build evaluates the project's declarations.</summary>
    static string? DeclaredFramework(string? requested, GatePlan? plan)
    {
        var framework = requested ?? plan?.selection.framework;
        if (framework is null) return null;
        if (string.IsNullOrWhiteSpace(framework))
            throw new ArgumentException("--framework requires a target framework name.");
        if (!framework.Equals(SupportedProjectFramework, StringComparison.OrdinalIgnoreCase))
            throw new ArgumentException($"A project gate supports only {SupportedProjectFramework}.");
        if (plan is not null && !framework.Equals(plan.selection.framework, StringComparison.OrdinalIgnoreCase))
            throw new ArgumentException("--framework differs from the project's saved plan. " +
                "Run --plan again with the requested framework.");
        return SupportedProjectFramework;
    }

    /// <summary>Read the selected project's literal proof items without evaluating MSBuild.</summary>
    static LoadedGates LoadProjectProofs(string project, string? framework)
    {
        var directory = Path.GetDirectoryName(project)!;
        var text = File.ReadAllText(project);
        using var reader = XmlReader.Create(new StringReader(text));
        var root = XDocument.Load(reader).Root;
        if (root?.Name != "Project" || root.Attribute("Condition") is not null)
            throw new InvalidDataException("Expected an SDK project with a Project root.");
        string? package = null;
        List<ProofGateEntry> entries = [];
        // Inspect all occurrences so a conditional or nested declaration cannot silently drop a proof.
        foreach (var item in root.Descendants().Where(element =>
            element.Name.LocalName.Equals("LeanCILProof", StringComparison.OrdinalIgnoreCase)))
        {
            var entry = ProjectProof(item, root, directory);
            var owner = FindProofPackage(entry.proof);
            if (owner is null || !Under(owner, directory) || (package is not null && owner != package))
                throw new InvalidDataException("All LeanCILProof items must share one Lake package in the project.");
            package = owner;
            entries.Add(entry);
        }
        if (package is null)
            throw new InvalidDataException("Declare LeanCILProof items or pass --method, --proof and --theorem.");
        var output = Path.Combine(directory, ".work", "leancil", Path.GetFileName(project));
        var gates = Path.Combine(output, "gates");
        var manifest = new GateManifest(1, package, gates, [.. entries]);
        var rows = GateRows(manifest, directory, package, gates, [], ProjectBuild(project, output, framework));
        // Bind the project in the consumer checkout, independent of the worker's absolute checkout path.
        var relative = GitRevParse(directory, "--show-prefix") + Path.GetFileName(project);
        var digest = ContentKey(relative + "\0" + Path.GetRelativePath(directory, package).Replace('\\', '/') +
            "\0" + text.ReplaceLineEndings("\n") + (framework is null ? "" : "\0" + framework));
        return new(project, directory, package, gates, rows, digest, [], []);
    }

    /// <summary>
    /// Reads and checks the whole manifest and its catalogs. With `materialize`, first writes every catalog's
    /// sources and every template-generated proof, before anything reads or hashes a proof source.
    /// </summary>
    static LoadedGates LoadGates(string manifestPath, bool materialize)
    {
        var directory = Path.GetDirectoryName(manifestPath)!;
        var manifest = JsonSerializer.Deserialize<GateManifest>(File.ReadAllText(manifestPath), GateManifestJson)
            ?? throw new InvalidDataException("Missing gate manifest.");
        if (manifest.schema != 1 || string.IsNullOrWhiteSpace(manifest.proofRoot) ||
            string.IsNullOrWhiteSpace(manifest.outputRoot) || manifest.gates is null ||
            manifest.gates.Length + (manifest.catalogs?.Length ?? 0) == 0)
            throw new InvalidDataException("Expected schema 1, proofRoot, outputRoot, and gates or catalogs.");
        var proofRoot = Path.TrimEndingDirectorySeparator(Path.GetFullPath(manifest.proofRoot, directory));
        var outputRoot = Path.GetFullPath(manifest.outputRoot, directory);
        var catalogPaths = (manifest.catalogs ?? []).Select(path => string.IsNullOrWhiteSpace(path)
            ? throw new InvalidDataException("A catalog path is empty.") : Path.GetFullPath(path, directory)).ToArray();
        if (catalogPaths.Distinct(GatePathComparer).Count() != catalogPaths.Length)
            throw new InvalidDataException("The manifest lists a catalog twice.");
        var catalogs = catalogPaths.Select(LoadBindingCatalog).ToArray();
        string[] Prefixes(string[]? paths) => [.. (paths ?? []).Select(path => string.IsNullOrWhiteSpace(path)
            ? throw new InvalidDataException("A selection prefix is empty.")
            : Path.TrimEndingDirectorySeparator(Path.GetFullPath(path, directory)))];
        var all = Prefixes(manifest.selection?.all);
        var ignore = Prefixes(manifest.selection?.ignore);
        if (all.FirstOrDefault(prefix => ignore.Any(other => Under(prefix, other) || Under(other, prefix))) is
            { } overlap)
            throw new InvalidDataException("Selection prefix " + CliPaths.Display(overlap) +
                " overlaps between all and ignore.");
        var rows = GateRows(manifest, directory, proofRoot, outputRoot, catalogs);
        if (materialize)
        {
            foreach (var catalog in catalogs)
            {
                var (_, strays) = MaterializeBindings(catalog, check: false);
                if (strays.Count > 0)
                    throw new InvalidDataException($"Stale generated binding sources under " +
                        $"{CliPaths.Display(catalog.GeneratedRoot)}:\n  " + string.Join("\n  ", strays));
            }
            foreach (var row in rows)
                foreach (var generated in row.Generated) InstantiateGenerated(row, generated, proofRoot);
        }
        // The digest covers what defines the rows; proof and template contents are bound by the revision.
        var defining = new StringBuilder(File.ReadAllText(manifestPath).ReplaceLineEndings("\n"));
        foreach (var path in catalogPaths)
            defining.Append("\n\0").Append(Path.GetRelativePath(directory, path).Replace('\\', '/')).Append('\n')
                .Append(File.ReadAllText(path).ReplaceLineEndings("\n"));
        return new(manifestPath, directory, proofRoot, outputRoot, rows, ContentKey(defining.ToString()), all, ignore);
    }

    /// <summary>
    /// The rows the filters and changed paths select, in manifest order, or null when none is selected. A changed
    /// path outside proofs, templates, catalogs and the manifest builds and extracts the candidates to select
    /// by their method's sources, which is the only build or extraction selection performs.
    /// </summary>
    static List<GateRow>? SelectGates(LoadedGates gates, GateOptions options)
    {
        var rows = gates.Rows;
        foreach (var prefix in options.Only)
            if (!rows.Any(row => OnlySelects(prefix, row)))
                throw new ArgumentException("--only " + prefix + " names no row of the manifest.");
        var selected = rows.Where(row =>
            (options.Method is null || row.Method.Contains(options.Method, StringComparison.Ordinal)) &&
            (options.Profile is null || row.Profile == options.Profile) &&
            (options.Only.Count == 0 || options.Only.Any(prefix => OnlySelects(prefix, row)))).ToList();
        if (options.Changed.Count == 0) return selected.Count == 0 ? null : selected;

        var changed = options.Changed.Where(path => !gates.Ignore.Any(prefix => Under(path, prefix)))
            .ToHashSet(GatePathComparer);
        if (changed.Count == 0) return null;
        // A deleted or renamed source may have disappeared from the current PDBs or import graph.
        bool MissingSource(string path) => (CSharpSource(path) ||
            (Path.GetExtension(path) == ".lean" && Under(path, gates.ProofRoot))) && !File.Exists(path);
        if (changed.Any(path => MissingSource(path) || gates.All.Any(prefix => Under(path, prefix))))
            return selected.Count == 0 ? null : selected;
        HashSet<string>? affectedSources = null;
        bool ProofAffected(string proof) => (affectedSources ??= AffectedSources(gates.ProofRoot,
            selected.SelectMany(row => new[] { row.Expect == "unchanged" ? null : row.Proof, row.RefutationProof })
                .OfType<string>(), changed)).Contains(proof);
        // Import files are left out: a row can resolve a sidecar's implementation beside it or beside its
        // assembly without naming it, so only its extraction tells whether a changed import affects it.
        var inputs = rows.SelectMany(row => row.Generated.Select(generated => generated.Template).Concat(row.Inputs))
            .ToHashSet(GatePathComparer);
        // Removing a closer SDK pin or MSBuild response file can expose one higher up.
        var buildDirectories = changed.Where(path => GatePathComparer.Equals(Path.GetFileName(path), "global.json") ||
                GatePathComparer.Equals(Path.GetFileName(path), "Directory.Build.rsp"))
            .Select(path => Path.GetDirectoryName(path)!).ToArray();
        bool InputAffected(GateRow row) => changed.Contains(gates.Path) ||
            (row.Build is { } build && buildDirectories.Any(directory => Under(build.Project, directory))) ||
            (row.Assembly is { } assembly && changed.Contains(assembly)) || row.References.Any(changed.Contains) ||
            row.Generated.Any(generated => changed.Contains(generated.Template)) ||
            row.Inputs.Any(changed.Contains) || row.ImportFiles.Any(changed.Contains) ||
            (row.ExtractionProfile.StartsWith('@') && changed.Contains(row.ExtractionProfile[1..])) ||
            (row.Expect != "unchanged" && ProofAffected(row.Proof)) ||
            (row.RefutationProof is not null && ProofAffected(row.RefutationProof));
        // Changes to proofs, templates, catalogs and the manifest select without building or extracting anything.
        if (changed.All(path => Path.GetExtension(path) == ".lean" || inputs.Contains(path) ||
            GatePathComparer.Equals(path, gates.Path)))
            selected = [.. selected.Where(InputAffected)];
        else if (selected.Count > 0)
        {
            PrepareGateRows(gates, selected, planning: options.PlanCount is not null);
            var affected = selected.Where(row => row.Failed || row.Extraction is null || InputAffected(row) ||
                (row.Build is { } build && changed.Any(path => Under(path, Path.GetDirectoryName(build.Project)!))))
                .ToHashSet();
            affected.UnionWith(RowsWithChangedMethods([.. selected.Where(row => !affected.Contains(row))], changed));
            selected = [.. selected.Where(affected.Contains)];
        }
        return selected.Count == 0 ? null : selected;
    }

    /// <summary>
    /// The proofs and package sources a changed path can affect: a changed source and everything that imports it,
    /// or every proof when the package's Lake configuration changed. Only sources that `proofs` reach count.
    /// </summary>
    static HashSet<string> AffectedSources(string root, IEnumerable<string> proofs, HashSet<string> changed)
    {
        var pending = new Queue<string>(proofs);
        var modules = new PackageModules(root);
        var configuration = LakeConfigurationFiles.Select(name => Path.Combine(root, name)).ToHashSet(GatePathComparer);
        if (configuration.Any(changed.Contains)) return [.. pending];

        var importers = new Dictionary<string, List<string>>(StringComparer.Ordinal);
        // A proof that imports a configuration file does not depend on that file's own imports.
        var reached = new HashSet<string>(configuration, StringComparer.Ordinal);
        while (pending.TryDequeue(out var path))
        {
            if (!File.Exists(path) || !reached.Add(path)) continue;
            foreach (var source in modules.ImportedBy(path))
            {
                if (importers.TryGetValue(source, out var known)) known.Add(path);
                else importers.Add(source, [path]);
                pending.Enqueue(source);
            }
        }
        var affected = new HashSet<string>(StringComparer.Ordinal);
        pending = new(reached.Where(changed.Contains));
        while (pending.TryDequeue(out var path))
            if (affected.Add(path) && importers.TryGetValue(path, out var known))
                foreach (var importer in known) pending.Enqueue(importer);
        return affected;
    }

    /// <summary>Whether `--only prefix` selects `row`: its id is the prefix or starts with it and `/`.</summary>
    static bool OnlySelects(string prefix, GateRow row) =>
        row.Name == prefix || row.Name.StartsWith(prefix + "/", StringComparison.Ordinal);

    /// <summary>A failed row must not keep a certificate or failure report from an earlier run.</summary>
    static void ClearGateReports(string output)
    {
        if (!Directory.Exists(output)) return;
        foreach (var name in new[] { "verified.json", FailureReports.FileName })
        {
            var path = Path.Combine(output, name);
            if (File.Exists(path)) File.Delete(path);
        }
    }

    /// <summary>
    /// Builds and extracts `selected` and the rows their program and statement comparisons need, once each, after
    /// removing each such row's earlier certificate and failure report.
    /// </summary>
    static void PrepareGateRows(LoadedGates gates, List<GateRow> selected, bool planning = false)
    {
        var production = gates.Rows.Where(row => row.Variant == "production")
            .ToDictionary(row => (row.Gate, row.Profile));
        var needed = selected.SelectMany(row => new[]
        {
            row.ProgramBase, row.ComparesStatement ? production[(row.Gate, row.Profile)] : null
        }).OfType<GateRow>().ToHashSet();
        needed.UnionWith(selected);
        var prepared = gates.Rows.Where(row => needed.Contains(row) &&
            row.Extraction is null && row.ExtractionStatus is null && row.BuildStatus is null).ToList();
        foreach (var row in prepared) ClearGateReports(row.Output);
        BuildGateProjects(prepared);
        // Keep rows without an assembly in the plan. One missing DLL would force the entire batch to retry.
        if (planning) prepared.RemoveAll(row => !File.Exists(row.Assembly));
        ExtractGateRows(prepared);
    }

    /// <summary>The rows in one group of a plan for this manifest.</summary>
    static List<GateRow> PlannedRows(LoadedGates gates, GatePlan plan, string group)
    {
        var rows = gates.Rows.Select((row, index) => (row, index)).ToDictionary(entry => entry.row.Name,
            StringComparer.Ordinal);
        var planned = plan.groups.SingleOrDefault(candidate => candidate.id == group) ??
            throw new ArgumentException("The plan has no group " + group + ".");
        return [.. planned.rows.Select(id => rows.TryGetValue(id, out var entry) ? entry
            : throw new InvalidDataException("The plan names row " + id + ", which the manifest does not have."))
            .OrderBy(entry => entry.index).Select(entry => entry.row)];
    }

    static GatePlan ReadGatePlan(string path)
    {
        try
        {
            var plan = JsonSerializer.Deserialize<GatePlan>(File.ReadAllText(path), GateManifestJson);
            if (plan is { manifest: not null, selected: not null, groups: not null, selection: not null } &&
                !plan.groups.Any(group => group?.id is null || group.rows is null))
                return plan;
        }
        catch (JsonException) { }
        throw new InvalidDataException("Not a gate plan: " + CliPaths.Display(path));
    }

    /// <summary>
    /// Prints a plan of at most `--plan` groups for `selected`. Each gate and profile is one unit, priced from the
    /// `--costs` results: its recorded rows' mean seconds, scaled to its selected rows, else its method's median
    /// unit, else the median of all recorded units, else 1. Units are assigned largest first, ties by id, each to
    /// the lightest group, ties by group number, so the same inputs give the same plan.
    /// </summary>
    static int PrintGatePlan(LoadedGates gates, GateOptions options, List<GateRow> selected)
    {
        var seconds = new Dictionary<string, List<double>>(StringComparer.Ordinal);
        foreach (var path in options.Costs)
            foreach (var row in ReadGateResults(path).rows)
                if (row?.id is not null && double.IsFinite(row.elapsedSeconds) && row.elapsedSeconds >= 0)
                    (seconds.TryGetValue(row.id, out var list) ? list : seconds[row.id] = []).Add(row.elapsedSeconds);
        double? Recorded(IEnumerable<GateRow> rows)
        {
            var known = rows.Where(row => seconds.ContainsKey(row.Name)).ToArray();
            return known.Length == 0 ? null
                : known.Sum(row => seconds[row.Name].Average()) * rows.Count() / known.Length;
        }
        static double? Median(IEnumerable<double> values)
        {
            var sorted = values.Order().ToArray();
            return sorted.Length == 0 ? null : sorted.Length % 2 == 1 ? sorted[sorted.Length / 2]
                : (sorted[sorted.Length / 2 - 1] + sorted[sorted.Length / 2]) / 2;
        }
        var recordedUnits = gates.Rows.GroupBy(row => (row.Gate, row.Profile))
            .Select(unit => (unit.First().Method, Cost: Recorded(unit)))
            .Where(unit => unit.Cost is not null).ToArray();
        var overall = Median(recordedUnits.Select(unit => unit.Cost!.Value));
        var methodCosts = recordedUnits.GroupBy(unit => unit.Method, unit => unit.Cost!.Value, StringComparer.Ordinal)
            .ToDictionary(group => group.Key, group => Median(group), StringComparer.Ordinal);
        var units = selected.GroupBy(row => (row.Gate, row.Profile)).Select(unit =>
        {
            var method = unit.First().Method;
            var cost = Recorded(unit) ?? methodCosts.GetValueOrDefault(method) ?? overall ?? 1;
            return (Id: unit.Key.Gate + "/" + unit.Key.Profile, Rows: unit.ToList(), Cost: cost);
        }).OrderByDescending(unit => unit.Cost).ThenBy(unit => unit.Id, StringComparer.Ordinal).ToArray();
        var count = Math.Min(options.PlanCount!.Value, units.Length);
        var loads = new double[count];
        var members = Enumerable.Range(0, count).Select(_ => new List<GateRow>()).ToArray();
        var jobs = new PriorityQueue<int, (double Load, int Index)>();
        for (var index = 0; index < count; index++) jobs.Enqueue(index, (0, index));
        foreach (var unit in units)
        {
            var lightest = jobs.Dequeue();
            loads[lightest] += unit.Cost;
            members[lightest].AddRange(unit.Rows);
            jobs.Enqueue(lightest, (loads[lightest], lightest));
        }
        var order = selected.Select((row, index) => (row, index)).ToDictionary(pair => pair.row, pair => pair.index);
        var plan = new GatePlan(gates.Digest, GitRevision(gates.Directory),
            new(options.Method, options.Profile, [.. options.Only],
                [.. options.Changed.Select(path => Path.GetRelativePath(gates.Directory, path).Replace('\\', '/'))
                    .Order(StringComparer.Ordinal)], options.PlanCount.Value, options.Framework),
            [.. selected.Select(row => row.Name)],
            [.. members.Select((rows, index) => new GatePlanGroup("job-" + (index + 1),
                [.. rows.OrderBy(row => order[row]).Select(row => row.Name)], Math.Round(loads[index], 3)))]);
        if (options.Batch.Json)
        {
            Console.WriteLine(JsonSerializer.Serialize(plan, Json).ReplaceLineEndings("\n"));
            return 0;
        }
        foreach (var group in plan.groups)
            Console.WriteLine($"{group.id} ({group.cost:F3}s): {string.Join(' ', group.rows)}");
        Console.WriteLine($"Plan: {plan.groups.Length} groups of {plan.selected.Length} rows for manifest " +
            plan.manifest + ".");
        return 0;
    }

    /// <summary>
    /// Checks that the results files under `--require-results` hold exactly one passing result for each row the
    /// plan selected, all made from the plan's manifest digest and revision, and reports each row that does not.
    /// </summary>
    static int RequireGateResults(LoadedGates gates, GateOptions options, GatePlan plan)
    {
        var directory = options.RequireResults!;
        var files = Directory.Exists(directory)
            ? Directory.EnumerateFiles(directory, "*.json", SearchOption.AllDirectories).Order(StringComparer.Ordinal)
                .ToArray() : [];
        var planned = plan.selected.ToHashSet(StringComparer.Ordinal);
        var pins = gates.Rows.Where(row => row.Pin is not null)
            .ToDictionary(row => row.Name, row => row.Pin!, StringComparer.Ordinal);
        var found = new Dictionary<string, List<(string File, GateResult Row)>>(StringComparer.Ordinal);
        var problems = new List<string>();
        foreach (var file in files)
        {
            var results = ReadGateResults(file);
            var foreign = results.manifest != plan.manifest || results.revision != plan.revision;
            foreach (var row in results.rows)
            {
                if (foreign)
                    problems.Add($"FOREIGN {row.id} in {CliPaths.Display(file)} (manifest {results.manifest}, " +
                        $"revision {results.revision ?? "none"})");
                else if (!planned.Contains(row.id))
                    problems.Add($"FOREIGN {row.id} in {CliPaths.Display(file)} (not in the plan)");
                else (found.TryGetValue(row.id, out var list) ? list : found[row.id] = []).Add((file, row));
            }
        }
        string[] passing = ["verified", VerifiedAssuming, VerifiedComposed, "rejected", "unchanged"];
        // Rows of different plan groups discharge each other's assumptions only once all results are read.
        var composed = Compose([.. found.Values.Where(list => list.Count == 1).Select(list => list[0].Row)]);
        foreach (var id in plan.selected)
        {
            if (!found.TryGetValue(id, out var results)) problems.Add("MISSING " + id);
            else if (results.Count > 1)
                problems.Add($"DUPLICATE {id} in " + string.Join(", ", results.Select(result =>
                    CliPaths.Display(result.File))));
            else if (pins.TryGetValue(id, out var pin) && passing.Contains(results[0].Row.status) &&
                results[0].Row.expectedContract != pin)
                problems.Add($"FAILED {id} (missing or different expected contract {pin.constant})");
            else if (pin?.witness is { } witness && passing.Contains(results[0].Row.status) &&
                (results[0].Row.status != "verified" || !WitnessMatches(witness, results[0].Row.nonVacuity)))
                problems.Add($"FAILED {id} (missing or different execution witness {witness.theorem})");
            else if (!passing.Contains(results[0].Row.status))
            {
                var row = results[0].Row;
                var kindNote = row.failure?.kind == FailureReports.ProcessInitFailed ||
                    row.refutation?.failure?.kind == FailureReports.ProcessInitFailed
                    ? $", kind: {FailureReports.ProcessInitFailed}" : "";
                problems.Add($"FAILED {id} (status: {row.status}, stage: {row.stage}{kindNote})");
            }
        }
        if (options.Batch.Json)
        {
            var unique = composed.ToDictionary(row => row.id, StringComparer.Ordinal);
            var merged = new GateResults(plan.manifest, plan.revision,
                [.. plan.selected.Where(unique.ContainsKey).Select(id => unique[id])]);
            Console.WriteLine(JsonSerializer.Serialize(new
            {
                passed = problems.Count == 0, problems, results = merged
            }, Json).ReplaceLineEndings("\n"));
            return problems.Count == 0 ? 0 : 1;
        }
        foreach (var problem in problems) Console.WriteLine(problem);
        foreach (var row in composed.Where(row => row.status == VerifiedComposed))
            Console.WriteLine($"COMPOSED {row.id}: every assumed contract is proved by another row");
        foreach (var row in composed.Where(row => row.status == VerifiedAssuming))
            Console.WriteLine($"ASSUMING {row.id}: verified only under contracts assumed without proof");
        PrintImportSummary(composed);
        Console.WriteLine(problems.Count == 0
            ? $"Results: all {plan.selected.Length} planned rows passed, from {files.Length} results files."
            : $"Results: {problems.Count} problems for {plan.selected.Length} planned rows in {files.Length} files.");
        return problems.Count == 0 ? 0 : 1;
    }

    /// <summary>Reads a results file that `gates --results` wrote; any other JSON is an error.</summary>
    static GateResults ReadGateResults(string path)
    {
        try
        {
            var results = JsonSerializer.Deserialize<GateResults>(File.ReadAllText(path));
            if (results is { manifest: not null, rows: not null } && !results.rows.Any(row => row?.id is null))
                return results;
        }
        catch (JsonException) { }
        throw new InvalidDataException("Not a gates results file: " + CliPaths.Display(path));
    }

    /// <summary>The commit `git rev-parse HEAD` names in `directory`, or null when there is none.</summary>
    static string? GitRevision(string directory) => GitRevParse(directory, "HEAD");

    static string? GitRevParse(string directory, string argument)
    {
        try
        {
            var result = Execute(["git", "rev-parse", argument], directory);
            return result.Code == 0 ? result.Stdout.TrimEnd('\r', '\n') : null;
        }
        catch (InvalidOperationException) { return null; }
    }

    /// <summary>Builds, extracts and verifies `selected`, and reports one result per row.</summary>
    static int RunGateRows(LoadedGates gates, List<GateRow> selected, BatchOptions options)
    {
        var rows = gates.Rows;
        var production = rows.Where(row => row.Variant == "production").ToDictionary(row => (row.Gate, row.Profile));
        PrepareGateRows(gates, selected);
        if (options.CheckOnly && selected.Any(row => row.Expect == "rejected"))
            throw new ArgumentException("--check cannot evaluate mutation rejection expectations.");
        var decoderInputs = new Dictionary<string, TemplateEmitter.Variant>(StringComparer.Ordinal);
        TemplateEmitter.Variant Input(string output)
        {
            if (!decoderInputs.TryGetValue(output, out var input))
            {
                input = Nethermind.LeanCIL.Program.ReadDecoderInput(output, gateInput: true);
                decoderInputs.Add(output, input);
            }
            return input;
        }
        foreach (var row in selected.Where(row => row.ProgramBase is not null && !row.Failed))
            CompareGateProgram(row, row.ProgramBase!, Input);

        foreach (var row in selected.Where(row => row.Failed && !options.Json))
        {
            var kindNote = row.Error is not null && FailureReports.IsProcessInitFailure(row.Error)
                ? $", kind: {FailureReports.ProcessInitFailed}" : "";
            Console.WriteLine($"FAIL {row.Name} (stage: {row.Stage}{kindNote})");
            CliDiagnostics.Write(new CliFailure(row.Stage!, new InvalidOperationException(row.Error)), row.Stage!,
                invalid: true);
        }
        foreach (var row in selected.Where(row => row.Expect == "unchanged" && !row.Failed && !options.Json))
            Console.WriteLine($"PASS unchanged {row.Name} (program {row.ExpectedProgram})");

        // Production verifies first and reports its statement; variants compared with it verify in a second batch.
        // Compile-only runs audit no statement, so they compare none.
        var compared = options.CheckOnly ? [] : selected.Where(row => row.ComparesStatement && !row.Failed).ToList();
        var origins = compared.Select(row => production[(row.Gate, row.Profile)]).Except(selected);
        var requests = new List<BatchRequest>();
        var requestIndex = new Dictionary<GateRow, (int? Refutation, int Proof)>();
        // A refutation precedes the proof it accompanies, so the proof's request owns the output.
        void Request(GateRow row)
        {
            int? refutation = null;
            if (row.RefutationProof is not null)
            {
                refutation = requests.Count;
                requests.Add(new(row.Output, row.RefutationProof, row.RefutationTheorem!, "verified"));
            }
            requestIndex[row] = (refutation, requests.Count);
            // A rejected variant's own proof must fail at proof checking; its refutation is the request above.
            requests.Add(new(row.Output, row.Proof, row.Theorem, row.Expect == "rejected" ? "unproved" : row.Expect));
        }
        foreach (var row in selected.Except(compared).Concat(origins)
            .Where(row => !row.Failed && row.Expect != "unchanged"))
            Request(row);
        var firstCount = requests.Count;
        foreach (var row in compared) Request(row);
        Directory.CreateDirectory(gates.OutputRoot);
        File.WriteAllText(Path.Combine(gates.OutputRoot, "requests.json"),
            JsonSerializer.Serialize(new BatchManifest(1, gates.ProofRoot, [.. requests]), Json) + "\n");
        var statements = new StatementRequest?[requests.Count];
        foreach (var (row, index) in requestIndex.Where(pair => pair.Key.Variant == "production" && !options.CheckOnly))
            statements[index.Proof] = new(Term: true, Pin: row.Pin);
        var first = Run(0, firstCount);
        foreach (var row in compared)
        {
            var origin = requestIndex.TryGetValue(production[(row.Gate, row.Profile)], out var at)
                ? first.Verified[at.Proof]?.statementIdentity?.term : null;
            var index = requestIndex[row];
            // Without production's statement the variant still verifies, and its statement is unavailable; a raw
            // statement has no counterexample predicate, so a refutation of it is never compared.
            bool refuted = row.Expect == "rejected";
            string? expected = origin is { } term && (!refuted || StatesContract(term))
                ? term.GetRawText() : null;
            // Missing production evidence must also block publication of a pinned variant's certificate.
            if (expected is not null || row.Pin is not null)
                statements[refuted ? index.Refutation!.Value : index.Proof] = new(false, expected, refuted, row.Pin);
        }
        var second = Run(firstCount, requests.Count);
        var run = new BatchRun([.. first.Results, .. second.Results],
            [.. first.Reports.Concat(second.Reports).Select(node => node?.DeepClone())],
            [.. first.Verified, .. second.Verified]);

        BatchRun Run(int start, int end) => start == end ? new([], [], [])
            : RunBatch(new BatchManifest(1, gates.ProofRoot, [.. requests.Skip(start).Take(end - start)]),
                gates.OutputRoot, options, [.. statements.Skip(start).Take(end - start)]);
        Report? Verified(int? index) => index is { } at ? run.Verified[at] : null;
        // A compared variant also depends on production when the selection omits production itself.
        static string? ContractProblem(GateRow row, Report proved)
        {
            if (row.Pin is not { } pin) return null;
            if (proved.statementIdentity?.expectedContract != pin)
                return $"No audit of the expected contract {pin.constant} for {row.Name}.";
            return pin.witness is { } witness && !WitnessMatches(witness, proved.statementIdentity.nonVacuity)
                ? $"No audit of the execution witness {witness.theorem} for {row.Name}." : null;
        }
        var invalidClaims = new Dictionary<GateRow, string>();
        foreach (var (row, index) in requestIndex)
        {
            if (options.CheckOnly || row.Variant != "production" || Verified(index.Proof) is not { } proved)
                continue;
            var problem = ContractProblem(row, proved) ??
                GateClaimProblem(proved.theorem, proved.statementIdentity?.holds, ReadIdentity(row.Output));
            if (problem is null) continue;
            invalidClaims.Add(row, problem);
            File.Delete(Path.Combine(row.Output, "verified.json"));
        }
        (GateStatement?, string?) Statement(GateRow row)
        {
            if (options.CheckOnly || !requestIndex.TryGetValue(row, out var index)) return (null, null);
            if (row.Variant == "production") return (null, invalidClaims.GetValueOrDefault(row));
            var own = Verified(row.Expect == "rejected" ? index.Refutation : index.Proof);
            if (own is not null && ContractProblem(row, own) is { } error) return (null, error);
            if (row.Statement == "independent")
                return (new("independent", null, own is null ? null : StatementOf(own)), null);
            var origin = production[(row.Gate, row.Profile)];
            if (invalidClaims.TryGetValue(origin, out var problem)) return (null, problem);
            var verified = requestIndex.TryGetValue(origin, out var at);
            return CompareStatement(row.Expect == "rejected", own?.theorem ?? row.Theorem,
                $"Production {origin.Name}", origin.Stage ?? (verified ? run.Results[at.Proof].stage : "build"),
                verified ? Verified(at.Proof) : null, own);
        }
        var results = Compose(selected.Select(row => GateOutcome(row, options.CheckOnly,
            requestIndex.TryGetValue(row, out var index) ? index : null, run.Results, Statement(row),
            requestIndex.TryGetValue(row, out var at) ? Verified(at.Refutation ?? at.Proof) : null,
            gates.ProofRoot)).ToArray());
        var failed = results.Count(result => result.status == "failed");
        var processInitFailed = results.Count(result => result.status == "failed" &&
            (result.failure?.kind == FailureReports.ProcessInitFailed ||
                result.refutation?.failure?.kind == FailureReports.ProcessInitFailed));
        var failedSummary = processInitFailed > 0
            ? $"{failed} failed ({processInitFailed} {FailureReports.ProcessInitFailed})"
            : $"{failed} failed";
        foreach (var (row, result) in selected.Zip(results).Where(pair => pair.Second.stage == StatementIdentityStage))
        {
            // A certifying variant whose statement differs from production's keeps no certificate.
            if (row.Expect == "verified" && row.Variant != "production")
                File.Delete(Path.Combine(row.Output, "verified.json"));
            if (options.Json) continue;
            Console.WriteLine($"FAIL {row.Name} (stage: {StatementIdentityStage})");
            CliDiagnostics.Write(new CliFailure(StatementIdentityStage, new InvalidOperationException(result.error)),
                StatementIdentityStage, invalid: true);
        }
        foreach (var (row, result) in selected.Zip(results))
            if (!options.Json && row.Pin is not null && result.status == "failed" && result.stage == "theorem audit")
                Console.WriteLine($"FAIL {row.Name} (expected contract {row.Pin.constant})");
        foreach (var result in results.Where(result => result.status == VerifiedAssuming && !options.Json))
            Console.WriteLine($"ASSUMING {result.id}: verified only under imported contracts assumed without proof; " +
                $"see {CliPaths.Display(Path.Combine(result.output, "verified.json"))}");
        foreach (var result in results.Where(result => result.status == VerifiedComposed && !options.Json))
            Console.WriteLine($"COMPOSED {result.id}: every contract it assumes is proved by another row: " +
                string.Join(", ", result.assumes!.Select(contract => contract.identity)));
        foreach (var result in results.Where(result => result.status == "failed" && result.error is null))
            if (!options.Json)
            {
                var kindNote = result.refutation!.failure?.kind == FailureReports.ProcessInitFailed
                    ? $", kind: {FailureReports.ProcessInitFailed}" : "";
                Console.WriteLine($"FAIL {result.id} (refutation {result.refutation.theorem}, " +
                    $"stage: {result.refutation.stage}{kindNote})");
            }
        if (options.ResultsPath is not null)
        {
            Directory.CreateDirectory(Path.GetDirectoryName(options.ResultsPath)!);
            File.WriteAllText(options.ResultsPath, JsonSerializer.Serialize(
                new GateResults(gates.Digest, GitRevision(gates.Directory), results), Json) + "\n");
        }
        if (options.Json)
            Console.Write(VerifyReports.Serialize(new JsonObject
            {
                ["schema"] = VerifyReports.BatchSchema,
                ["passed"] = results.Length - failed,
                ["failed"] = failed,
                ["variants"] = JsonSerializer.SerializeToNode(results, Json),
                ["requests"] = run.Reports,
            }));
        else
        {
            PrintImportSummary(results);
            Console.WriteLine($"Gates: {results.Length - failed} passed, {failedSummary} of {results.Length} " +
                "variant profiles." + (options.CheckOnly ? " No verification certificate." : ""));
        }
        return failed == 0 ? 0 : 1;
    }

    /// <summary>A caller can rely on both published contracts and unproved assumptions.</summary>
    static void PrintImportSummary(GateResult[] rows)
    {
        int none = 0, published = 0, assuming = 0, composed = 0, unknown = 0;
        foreach (var row in rows)
        {
            if (row.status == VerifiedAssuming) assuming++;
            else if (row.status == VerifiedComposed) composed++;
            else if (row.status != "verified") continue;
            if (row.importAssurance is not { } imports) unknown++;
            else if (imports.published.Length > 0)
            {
                published++;
                Console.WriteLine($"PUBLISHED {row.id}: conditional on {string.Join(", ", imports.published)}");
            }
            else if (imports.assumed.Length == 0) none++;
        }
        if (none + published + assuming + composed + unknown == 0) return;
        Console.WriteLine("Contract imports:" +
            (none > 0 ? $" {none} with no contract imports." : "") +
            (published > 0 ? $" {published} conditional on published contracts." : "") +
            (assuming > 0 ? $" {assuming} verified assuming unproved contracts." : "") +
            (composed > 0 ? $" {composed} verified by composing proved contracts." : "") +
            (unknown > 0 ? $" {unknown} with unknown import information." : ""));
    }

    /// <summary>
    /// The production row and variant rows of every gate of the manifest and its catalogs, in manifest order
    /// with catalog gates last, after checking all of them. Paths are resolved; nothing is built, written or
    /// extracted.
    /// </summary>
    static List<GateRow> GateRows(GateManifest manifest, string directory, string proofRoot, string outputRoot,
        BindingCatalog[] catalogs, GateBuildPlan? projectBuild = null)
    {
        var plainDirectories = new HashSet<string>(StringComparer.Ordinal);
        var projects = new Dictionary<string, GateProject>(StringComparer.Ordinal);
        foreach (var (name, project) in manifest.projects ?? [])
        {
            if (!SafeGateName(name) || project is null || string.IsNullOrWhiteSpace(project.path) ||
                string.IsNullOrWhiteSpace(project.assembly) ||
                Path.GetFileName(project.assembly) != project.assembly ||
                project.assembly.IndexOfAny(Path.GetInvalidFileNameChars()) >= 0)
                throw new InvalidDataException("Invalid project " + name +
                    ": expected path and an assembly file name.");
            CheckBuildProperties(name, project.properties);
            projects[name] = project;
        }
        string[]? generatedRoot = null;
        if (manifest.generatedRoot is not null)
        {
            CheckRelativeDirectory("generatedRoot", manifest.generatedRoot);
            generatedRoot = manifest.generatedRoot.Split('/');
        }
        // Each generated root belongs to one writer, so no catalog reports another's files as strays.
        var roots = catalogs.Select(catalog => (Owner: CliPaths.Display(catalog.Path), Root: catalog.GeneratedRoot))
            .ToList();
        if (generatedRoot is not null)
            roots.Add(("the manifest", Path.GetFullPath(manifest.generatedRoot!, proofRoot)));
        foreach (var (owner, root) in roots)
        {
            var relative = Path.GetRelativePath(proofRoot, root);
            if (!Under(root, proofRoot) || relative == "." ||
                relative.Split(Path.DirectorySeparatorChar).Any(ExcludedConsumerDirectory))
                throw new InvalidDataException($"The generatedRoot of {owner} must lie under proofRoot, in no " +
                    "directory verification skips.");
            if (roots.FirstOrDefault(other => other.Owner != owner && (Under(root, other.Root) ||
                Under(other.Root, root))) is { Owner: not null } overlap)
                throw new InvalidDataException($"The generatedRoot of {owner} overlaps that of {overlap.Owner}.");
        }
        var manifestMethods = manifest.gates.Where(gate => gate is not null).Select(gate => gate.method)
            .ToHashSet(StringComparer.Ordinal);
        var catalogGates = catalogs.SelectMany(catalog => catalog.Gates.Select(gate =>
            manifestMethods.Contains(gate.Method)
            ? throw new InvalidDataException($"The manifest lists a gate for {gate.Method}, which " +
                $"{CliPaths.Display(catalog.Path)} also generates; give that proof as a handwritten catalog entry.")
            : (Entry: new ProofGateEntry(gate.Name, gate.Method, gate.Profiles, gate.Proof, gate.Theorem,
                    variants: gate.Variants, expectedContract: gate.ExpectedContract),
                gate.Inputs))).ToArray();
        var defaults = manifest.defaults ?? new();
        if (defaults.assembly is not null && defaults.build is not null)
            throw new InvalidDataException("defaults gives at most one of assembly or build.");
        var templates = new Dictionary<string, GateTemplate>(StringComparer.Ordinal);
        foreach (var (name, template) in manifest.templates ?? [])
        {
            if (!SafeGateName(name) || template is null || string.IsNullOrWhiteSpace(template.path) ||
                template.values?.Values.Any(value => value is null) == true)
                throw new InvalidDataException("Invalid template " + name +
                    ": expected a path and string or list-of-objects values.");
            foreach (var (key, value) in template.values ?? [])
                ValidateTemplateValue("template " + name, "template", key, value, allowReserved: true);
            templates[name] = template;
        }
        // Results, generated paths and --profile use a named profile's name; extraction reads its file.
        var profileFiles = new Dictionary<string, string>(StringComparer.Ordinal);
        foreach (var (name, file) in manifest.profiles ?? [])
        {
            if (!SafeGateName(name) || file is not ['@', _, ..])
                throw new InvalidDataException("Invalid profile " + name + ": expected a name and an @file.");
            if (BuiltInProfile(name))
                throw new InvalidDataException("Profile " + name + " has the name of a built-in profile.");
            profileFiles[name] = "@" + Path.GetFullPath(file[1..], directory);
        }

        GateBuildPlan? Plan(string owner, GateBuild? build)
        {
            if (build is null) return null;
            if (build.project is null || !projects.TryGetValue(build.project, out var project))
                throw new InvalidDataException(owner + " builds an undeclared project: " + build.project);
            CheckBuildProperties(owner, build.properties);
            var merged = new Dictionary<string, string>(project.properties ?? [], StringComparer.OrdinalIgnoreCase);
            foreach (var (name, value) in build.properties ?? []) merged[name] = value;
            var properties = new SortedDictionary<string, string>(merged, StringComparer.OrdinalIgnoreCase);
            var path = Path.GetFullPath(project.path, directory);
            var key = ContentKey(path + "\n" +
                string.Join("\n", properties.Select(pair => pair.Key + "=" + pair.Value)));
            return new(path, project.assembly, properties, Path.Combine(outputRoot, "builds", key[..16]));
        }

        // A template is a key of `templates` or a file path; values given at the use override the entry's.
        (string Path, Dictionary<string, TemplateValue> Values)? Template(string owner, string? template,
            Dictionary<string, TemplateValue>? values)
        {
            if (template is null)
                return values is null ? null
                    : throw new InvalidDataException(owner + " gives values without a template.");
            if (generatedRoot is null) throw new InvalidDataException("Templates need generatedRoot: " + owner);
            var merged = new Dictionary<string, TemplateValue>(StringComparer.Ordinal);
            var path = template;
            if (templates.TryGetValue(template, out var entry))
            {
                path = entry.path;
                foreach (var (name, value) in entry.values ?? []) merged[name] = value;
            }
            foreach (var (name, value) in values ?? [])
            {
                if (value is null)
                    throw new InvalidDataException(owner + " gives a null value for " + name);
                ValidateTemplateValue(owner, "template", name, value, allowReserved: true);
                merged[name] = value;
            }
            return (Within(proofRoot, path, plainDirectories), merged);
        }

        var rows = new List<GateRow>();
        var names = new HashSet<string>(StringComparer.OrdinalIgnoreCase);
        foreach (var (listed, inputs) in manifest.gates.Select(gate => (gate, Inputs: Array.Empty<string>()))
            .Concat(catalogGates))
        {
            if (listed is null) throw new InvalidDataException("A gate entry is null.");
            var gate = listed.assembly is null && listed.build is null
                ? listed with { assembly = defaults.assembly, build = defaults.build } : listed;
            gate = gate with
            {
                initializedTypes = gate.initializedTypes ?? defaults.initializedTypes,
                typeArguments = gate.typeArguments ?? defaults.typeArguments,
                references = gate.references ?? defaults.references,
                interfaceContracts = gate.interfaceContracts ?? defaults.interfaceContracts,
                interfaceSources = gate.interfaceSources ?? defaults.interfaceSources,
                imports = gate.imports ?? defaults.imports,
                importImplementations = gate.importImplementations ?? defaults.importImplementations,
                importSha256 = gate.importSha256 ?? defaults.importSha256,
                importInterfaceSha256 = gate.importInterfaceSha256 ?? defaults.importInterfaceSha256,
                assumptions = gate.assumptions ?? defaults.assumptions
            };
            var hasBuild = gate.build is not null || projectBuild is not null;
            if (!SafeGateName(gate.name) || !names.Add(gate.name) ||
                (gate.assembly is not null) == hasBuild || string.IsNullOrWhiteSpace(gate.method) ||
                string.IsNullOrWhiteSpace(gate.proof) || string.IsNullOrWhiteSpace(gate.theorem) ||
                gate.profiles is not { Length: > 0 } || gate.profiles.Any(string.IsNullOrWhiteSpace) ||
                gate.profiles.Distinct(StringComparer.Ordinal).Count() != gate.profiles.Length)
                throw new InvalidDataException("Invalid or duplicate gate entry " + gate.name + "; a gate gives " +
                    "one of assembly or build, or takes it from defaults.");
            ValidateContractPin(gate.name, gate.expectedContract, gate.variants);
            if (gate.expectedContract?.witness is not null &&
                (gate.imports is { Length: > 0 } || gate.interfaceContracts is { Length: > 0 } ||
                    gate.assumptions is not null))
                throw new InvalidDataException(
                    $"Gate {gate.name} cannot witness execution under imported or assumed contracts.");
            var gatePlan = projectBuild ?? Plan(gate.name, gate.build);
            var (imports, interfaces) = GateImports(gate, directory);
            if (gate.references?.Any(string.IsNullOrWhiteSpace) == true)
                throw new InvalidDataException("Gate " + gate.name + " lists an empty reference.");
            string[] references = [.. (gate.references ?? []).Select(path => Path.GetFullPath(path, directory))];
            if (references.Distinct(GatePathComparer).Count() != references.Length)
                throw new InvalidDataException("Gate " + gate.name + " lists a duplicate reference.");
            var gateRows = new List<GateRow>();
            foreach (var profile in gate.profiles)
                gateRows.Add(Row("production", "verified", gate.assembly, gatePlan, profile, gate.proof, null,
                    gate.theorem, gate.initializedTypes, null, null, null, null, null));
            var variants = new Dictionary<string, GateVariant>(StringComparer.OrdinalIgnoreCase);
            foreach (var variant in gate.variants ?? [])
            {
                var owner = gate.name + "/" + variant?.name;
                if (variant is null || !SafeGateName(variant.name) || variant.name.Equals("production",
                        StringComparison.OrdinalIgnoreCase) || !variants.TryAdd(variant.name, variant) ||
                    (variant.assembly is null) == (variant.build is null) ||
                    variant.expect is not ("certifies" or "rejected" or "unchanged") ||
                    variant.program is not (null or "same" or "different" or "renamed") ||
                    (variant.proof is null) != (variant.theorem is null) ||
                    (variant.refutation is null) == (variant.expect == "rejected") ||
                    variant.statement is not (null or "independent") ||
                    (variant.statement is not null && variant.expect != "certifies") ||
                    (variant.expect == "unchanged" && (variant.program is null || variant.proof is not null)) ||
                    (variant.programOf is not null && variant.program is null))
                    throw new InvalidDataException("Invalid or duplicate variant " + owner + ": it gives one of " +
                        "assembly or build, proof and theorem together, a refutation exactly when it expects " +
                        "rejection, a statement only when it certifies, and a program when it expects unchanged or " +
                        "names programOf; an unchanged variant gives no proof.");
                var profiles = variant.profiles ?? gate.profiles;
                if (profiles.Length == 0 || profiles.Distinct(StringComparer.Ordinal).Count() != profiles.Length ||
                    profiles.Any(profile => !gate.profiles.Contains(profile, StringComparer.Ordinal)))
                    throw new InvalidDataException("Variant " + owner +
                        " lists a profile its gate does not, or none.");
                var refutation = variant.refutation;
                if (refutation is not null && (string.IsNullOrWhiteSpace(refutation.theorem) ||
                    (refutation.proof is null) == (refutation.template is null)))
                    throw new InvalidDataException("Refutation of " + owner + " gives a theorem and either a proof " +
                        "or a template.");
                var refutationTemplate = Template("Refutation of " + owner, refutation?.template, refutation?.values);
                string? proofPath = null;
                (string, Dictionary<string, TemplateValue>)? proofTemplate = null;
                if (variant.proof is { } proof)
                {
                    if (proof.ValueKind == JsonValueKind.String) proofPath = proof.GetString();
                    else if (proof.ValueKind == JsonValueKind.Object &&
                        proof.Deserialize<GateTemplateUse>(GateManifestJson) is { } use)
                        proofTemplate = Template("Proof of " + owner, use.template, use.values ?? []);
                    if (string.IsNullOrWhiteSpace(proofPath) && proofTemplate is null)
                        throw new InvalidDataException("Proof of " + owner + " gives a path or a template.");
                }
                var plan = Plan(owner, variant.build);
                foreach (var profile in profiles)
                    gateRows.Add(Row(variant.name, variant.expect == "certifies" ? "verified" : variant.expect,
                        variant.assembly, plan, profile, proofPath ?? gate.proof, proofTemplate,
                        variant.theorem ?? gate.theorem, variant.initializedTypes ?? gate.initializedTypes,
                        variant.program, variant.programOf, refutation, refutationTemplate, variant.statement));
            }
            BindProgramComparisons(gate.name, variants, gateRows);
            rows.AddRange(gateRows);

            GateRow Row(string variant, string expect, string? assembly, GateBuildPlan? plan, string profile,
                string proof, (string Path, Dictionary<string, TemplateValue> Values)? proofTemplate, string theorem,
                string[]? initializedTypes, string? program, string? programOf, GateRefutation? refutation,
                (string Path, Dictionary<string, TemplateValue> Values)? refutationTemplate, string? statement)
            {
                var generated = new List<GateGenerated>();
                string Generate(string kind, (string Path, Dictionary<string, TemplateValue> Values) template)
                {
                    // Built-in and named profiles are path segments; a profile file is named by its content key.
                    string[] directories = [.. generatedRoot!, gate.name,
                        SafeGateName(profile) ? profile : ContentKey(profile)[..12], variant];
                    if (directories.Any(ExcludedConsumerDirectory))
                        throw new InvalidDataException("Generated proofs of " + gate.name + "/" + variant +
                            " would lie in a directory verification skips: " + string.Join('/', directories));
                    var relative = string.Join('/', directories) + "/" + kind + ".lean";
                    ProofBindingCatalog.CheckPath(relative);
                    var path = Within(proofRoot, relative, plainDirectories);
                    generated.Add(new(template.Path, template.Values, path, kind.ToLowerInvariant() + " template"));
                    return path;
                }
                var proofPath = proofTemplate is { } own ? Generate("Proof", own)
                    : Within(proofRoot, proof, plainDirectories);
                var refutationProof = refutationTemplate is { } negation ? Generate("Refutation", negation)
                    : refutation?.proof is { } given ? Within(proofRoot, given, plainDirectories) : null;
                return new()
                {
                    Gate = gate.name, Profile = profile, Variant = variant, Expect = expect,
                    Pin = expect switch
                    {
                        "unchanged" => null,
                        "rejected" when gate.expectedContract is { } pin => pin with { witness = null },
                        _ => gate.expectedContract
                    },
                    Output = Path.Combine(outputRoot, gate.name, ContentKey(profile)[..12], variant),
                    Proof = proofPath, Theorem = theorem,
                    Assembly = assembly is null ? null : Path.GetFullPath(assembly, directory), Build = plan,
                    ExpectedProgram = program, ProgramOf = programOf, RefutationProof = refutationProof,
                    RefutationTheorem = refutation?.theorem, Statement = statement, Generated = [.. generated],
                    InitializedTypes = initializedTypes, TypeArguments = gate.typeArguments, Method = gate.method,
                    Imports = [.. imports.Arguments(), .. interfaces.Arguments()],
                    References = references,
                    ImportFiles = [.. imports.Paths, .. imports.Implementations.Values, .. interfaces.Sources.Values,
                        .. Nethermind.LeanCIL.AssumedContracts.Files(imports.AssumedContracts)],
                    Inputs = inputs,
                    ExtractionProfile = profileFiles.TryGetValue(profile, out var file) ? file
                        : profile.StartsWith('@') ? "@" + Path.GetFullPath(profile[1..], directory) : profile
                };
            }
        }
        return rows;
    }

    static bool WitnessMatches(WitnessRequest witness, WitnessAudit? audit) =>
        audit is { axioms: not null } && audit.theorem == witness.theorem && audit.kind == witness.kind &&
        audit.axioms.All(axiom => ApprovedAxioms.Contains(axiom));

    /// <summary>A reviewed contract binds every proof of a gate, including certifying variants.</summary>
    static void ValidateContractPin(string gate, ContractPin? pin, GateVariant[]? variants)
    {
        if (pin is null) return;
        if (string.IsNullOrWhiteSpace(pin.constant) || pin.constant.Split('.').Any(string.IsNullOrEmpty) ||
            pin.constant.Any(char.IsWhiteSpace) || pin.sha256 is not { Length: 64 } ||
            !pin.sha256.All(char.IsAsciiHexDigitLower))
            throw new InvalidDataException($"Gate {gate} expectedContract requires a constant and lowercase SHA-256.");
        if (pin.witness is { } witness &&
            (witness.Predicate is null || !ContractModules.Name(witness.theorem)))
            throw new InvalidDataException($"Gate {gate} requires a named execution witness of kind " +
                "method-return, outcome-return or outcome-exception.");
        if (variants?.Any(variant => variant?.statement == "independent") == true)
            throw new InvalidDataException($"Gate {gate} has an expectedContract and cannot compare independently.");
    }

    /// <summary>
    /// The contract imports a gate names, as the `extract` options of the same names. Sidecar and implementation
    /// paths are relative to the manifest's directory.
    /// </summary>
    static (ImportOptions, InterfaceAssumptions) GateImports(ProofGateEntry gate, string directory)
    {
        var options = new ImportOptions();
        var interfaces = new InterfaceAssumptions();
        try
        {
            foreach (var contract in gate.interfaceContracts ?? [])
                interfaces.Add(InterfaceAssumptions.ContractOption, contract);
            foreach (var source in gate.interfaceSources ?? [])
                interfaces.Add(InterfaceAssumptions.SourceOption, source, directory);
            interfaces.Validate();
            foreach (var sidecar in gate.imports ?? []) options.Add("--import", sidecar, directory);
            foreach (var (option, values) in new[]
            {
                ("--import-implementation", gate.importImplementations), ("--import-sha256", gate.importSha256),
                ("--import-interface-sha256", gate.importInterfaceSha256)
            })
                foreach (var (name, value) in values ?? []) options.Add(option, name + "=" + value, directory);
            if (gate.assumptions is { Length: > 0 } assumptions)
                options.Add("--assume-contracts", assumptions, directory);
        }
        catch (ArgumentException error)
        {
            throw new InvalidDataException("Invalid contract import of gate " + gate.name + ": " + error.Message);
        }
        return (options, interfaces);
    }

    /// <summary>Checks the variant chains and binds each comparison to its row in the same profile.</summary>
    static void BindProgramComparisons(string gate, Dictionary<string, GateVariant> variants, List<GateRow> rows)
    {
        if (!rows.Any(row => row.ExpectedProgram is not null)) return;
        var resolved = new HashSet<string>(StringComparer.OrdinalIgnoreCase);
        foreach (var (name, variant) in variants)
        {
            if (variant.programOf is null || resolved.Contains(name)) continue;
            var path = new HashSet<string>(StringComparer.OrdinalIgnoreCase) { name };
            var next = variant.programOf;
            while (next is not null and not "production" && !resolved.Contains(next))
            {
                if (!variants.TryGetValue(next, out var target) || !path.Add(next))
                    throw new InvalidDataException("Variant " + gate + "/" + name + " compares its program " +
                        "with an unknown variant or through a cycle: " + next);
                next = target.programOf;
            }
            resolved.UnionWith(path);
        }

        var byProfile = rows.GroupBy(row => row.Profile, StringComparer.Ordinal).ToDictionary(group => group.Key,
            group => group.ToDictionary(row => row.Variant, StringComparer.OrdinalIgnoreCase), StringComparer.Ordinal);
        foreach (var row in rows.Where(row => row.ExpectedProgram is not null))
            row.ProgramBase = byProfile[row.Profile].GetValueOrDefault(row.ProgramOf ?? "production") ??
                throw new InvalidDataException("Variant " + row.Name + " compares its program with " +
                    row.ProgramOf + ", which does not run under profile " + row.Profile + ".");
    }

    /// <summary>Whether `name` selects a built-in execution profile, including a retired one.</summary>
    static bool BuiltInProfile(string name)
    {
        try
        {
            FeatureProfile.Select(name);
            return true;
        }
        catch (ArgumentException error) when (error.Message.StartsWith("Unknown execution profile",
            StringComparison.Ordinal))
        {
            return false;
        }
        catch (ArgumentException) { return true; }
    }

    /// <summary>Rejects build properties that are not plain MSBuild names and values, or that the tool owns.</summary>
    static void CheckBuildProperties(string owner, Dictionary<string, string>? properties)
    {
        foreach (var (name, value) in properties ?? [])
            if (!SimpleIdentifierPattern.IsMatch(name) || ReservedBuildProperties.Contains(name) ||
                value is null || value.IndexOfAny([';', ',', '%', '"', '\r', '\n']) >= 0)
                throw new InvalidDataException($"Invalid build property {name} of {owner}: names are MSBuild " +
                    "identifiers other than the output paths the tool sets, and values hold no ; , % or quote.");
    }

    /// <summary>
    /// Writes `generated` from its template, or removes the stale file and fails the row when the template is
    /// missing or its placeholders and values differ.
    /// </summary>
    static void InstantiateGenerated(GateRow row, GateGenerated generated, string proofRoot)
    {
        ProofBindingCatalog.CheckLinks(proofRoot, generated.Path);
        try
        {
            if (!File.Exists(generated.Template))
                throw new FileNotFoundException("Template not found: " + CliPaths.Display(generated.Template));
            var bytes = new UTF8Encoding(false).GetBytes(
                Instantiate(File.ReadAllText(generated.Template), generated.Values));
            if (File.Exists(generated.Path) && File.ReadAllBytes(generated.Path).AsSpan().SequenceEqual(bytes)) return;
            Directory.CreateDirectory(Path.GetDirectoryName(generated.Path)!);
            File.WriteAllBytes(generated.Path, bytes);
        }
        catch (Exception error) when (error is IOException or InvalidDataException)
        {
            // A variant's directory may not exist yet; a stale file from an earlier run must not be checked.
            if (File.Exists(generated.Path)) File.Delete(generated.Path);
            row.Fail(generated.Stage, error.Message);
        }
    }

    /// <summary>
    /// Build each distinct project and property set once. A failed build fails every row that uses it.
    /// </summary>
    static void BuildGateProjects(IEnumerable<GateRow> rows)
    {
        foreach (var group in rows.Where(row => row.Build is not null && !row.Failed)
            .GroupBy(row => row.Build!.Directory))
        {
            var plan = group.First().Build!;
            try { BuildGateProject(plan, group); }
            catch (Exception failure) when (failure is InvalidOperationException or IOException ||
                plan.AssemblyName is null && failure is InvalidDataException)
            {
                FailBuild(group, failure.Message);
            }
        }
    }

    /// <summary>Fail the affected rows at the build stage, preserving any earlier file error.</summary>
    static void FailBuild(IEnumerable<GateRow> rows, string message)
    {
        foreach (var row in rows)
        {
            row.BuildStatus = "failed";
            row.Fail("build", message);
        }
    }

    sealed record ProjectProperties(string UsingMicrosoftNETSdk, string TargetFramework, string TargetFrameworks,
        string TargetFileName, string TargetPath);
    sealed record ProjectItems(JsonElement[] ProjectReference);
    sealed record ProjectEvaluation(ProjectProperties Properties, ProjectItems Items);
    static readonly JsonSerializerOptions ProjectJson = new()
    {
        RespectRequiredConstructorParameters = true,
        RespectNullableAnnotations = true
    };

    /// <summary>Evaluate the SDK project with the same configuration and private paths as the build.</summary>
    static ProjectEvaluation EvaluateProject(string project, string[] arguments)
    {
        var result = Execute(["dotnet", "msbuild", project, .. arguments,
            "-getProperty:UsingMicrosoftNETSdk,TargetFramework,TargetFrameworks,TargetFileName,TargetPath",
            "-getItem:ProjectReference"], Path.GetDirectoryName(project), progress: "Evaluating " + project);
        if (result.Code != 0)
            throw new InvalidDataException("MSBuild could not evaluate the project.\n" + result.Output);
        ProjectEvaluation evaluation;
        try
        {
            evaluation = JsonSerializer.Deserialize<ProjectEvaluation>(result.Stdout, ProjectJson) ??
                throw new JsonException("Missing MSBuild project properties.");
        }
        catch (JsonException error)
        {
            throw new InvalidDataException("MSBuild did not return project properties.\n" + result.Output, error);
        }
        if (!evaluation.Properties.UsingMicrosoftNETSdk.Equals("true", StringComparison.OrdinalIgnoreCase))
            throw new InvalidDataException("A direct gate requires an SDK-style C# project.");
        return evaluation;
    }

    /// <summary>Select a declared framework before setting any global TargetFramework property.</summary>
    static string SelectFramework(ProjectProperties properties, string? requested)
    {
        var comparer = StringComparer.OrdinalIgnoreCase;
        if (properties.TargetFrameworks.Length != 0 && properties.TargetFramework.Length != 0)
            throw new InvalidDataException("Declare either TargetFramework or TargetFrameworks in Release.");
        if (properties.TargetFramework.Contains(';'))
            throw new InvalidDataException("Use TargetFrameworks to declare several frameworks.");
        const StringSplitOptions entries = StringSplitOptions.TrimEntries | StringSplitOptions.RemoveEmptyEntries;
        string[] frameworks = properties.TargetFrameworks.Length == 0
            ? [properties.TargetFramework.Trim()]
            : properties.TargetFrameworks.Split(';', entries).Distinct(comparer).ToArray();
        if (frameworks.Length == 0 || frameworks[0].Length == 0)
            throw new InvalidDataException("The project declares no target framework in Release.");
        if (requested is null && frameworks.Length > 1)
            throw new InvalidDataException(
                $"A multi-target project requires --framework {SupportedProjectFramework}.");
        var selected = frameworks.FirstOrDefault(name => requested is null || comparer.Equals(name, requested)) ??
            throw new InvalidDataException($"The project does not declare {requested} in Release.");
        if (!comparer.Equals(selected, SupportedProjectFramework))
            throw new InvalidDataException($"A project gate supports only {SupportedProjectFramework}.");
        return selected;
    }

    /// <summary>Resolve conditional output and project references in the selected inner build.</summary>
    static (string File, string[] Arguments) ProjectTarget(GateBuildPlan plan, string[] arguments, string output)
    {
        var evaluation = EvaluateProject(plan.Project, arguments);
        var selected = SelectFramework(evaluation.Properties, plan.Framework);
        if (evaluation.Properties.TargetFrameworks.Length != 0)
        {
            arguments = [.. arguments, "-p:TargetFramework=" + selected];
            evaluation = EvaluateProject(plan.Project, arguments);
        }
        var properties = evaluation.Properties;
        if (!properties.TargetFramework.Equals(selected, StringComparison.OrdinalIgnoreCase))
            throw new InvalidDataException("MSBuild did not select the requested target framework.");
        if (evaluation.Items.ProjectReference.Length != 0)
            throw new InvalidDataException("Build projects with ProjectReference separately and use a gate manifest.");
        string file = properties.TargetFileName;
        if (file != Path.GetFileName(file) || !file.EndsWith(".dll", StringComparison.OrdinalIgnoreCase) ||
            !GatePathComparer.Equals(properties.TargetPath, Path.Combine(output, file)))
            throw new InvalidDataException("Expected the project's TargetPath to name a DLL in the gate output.");
        return (file, arguments);
    }

    /// <summary>Only accept outputs cleared of earlier builds before invoking MSBuild.</summary>
    static List<IGrouping<string, GateRow>> PrepareBuildOutputs(IEnumerable<GateRow> rows, string output,
        string? directFile)
    {
        List<IGrouping<string, GateRow>> outputs = [];
        bool existing = Directory.Exists(output);
        foreach (var target in rows.GroupBy(row => row.Build!.AssemblyName ?? directFile!, StringComparer.Ordinal))
        {
            try
            {
                if (existing) File.Delete(Path.Combine(output, target.Key));
                outputs.Add(target);
            }
            catch (Exception error) when (error is IOException or UnauthorizedAccessException)
            {
                FailBuild(target, error.Message);
            }
        }
        return outputs;
    }

    /// <summary>Build into a private directory and resolve each requested assembly independently.</summary>
    static void BuildGateProject(GateBuildPlan plan, IEnumerable<GateRow> rows)
    {
        if (!File.Exists(plan.Project))
            throw new InvalidDataException("Project not found: " + CliPaths.Display(plan.Project));
        var output = Path.Combine(plan.Directory, "bin") + Path.DirectorySeparatorChar;
        var intermediate = Path.Combine(plan.Directory, "obj") + Path.DirectorySeparatorChar;
        // The SDK's artifacts layout keeps ordinary bin/ and obj/ outside its default source globs.
        string[] layout = plan.AssemblyName is null
            ? ["-p:UseArtifactsOutput=true", "-p:ArtifactsPath=" + plan.Directory] : [];
        // Global properties override a project's own, so a Directory.Build.props cannot redirect the outputs.
        string[] arguments = ["-nologo", "-v:q", .. layout, "-p:BaseOutputPath=" + output,
            "-p:OutputPath=" + output, "-p:OutDir=" + output, "-p:BaseIntermediateOutputPath=" + intermediate,
            "-p:IntermediateOutputPath=" + Path.Combine(intermediate, "build") + Path.DirectorySeparatorChar,
            "-p:MSBuildProjectExtensionsPath=" + intermediate,
            .. plan.Properties.Select(pair => $"-p:{pair.Key}={pair.Value}")];
        var (directFile, selected) = plan.AssemblyName is null
            ? ProjectTarget(plan, arguments, output) : (null, arguments);
        var outputs = PrepareBuildOutputs(rows, output, directFile);
        if (outputs.Count == 0) return;
        // A separate dotnet build restore can visit every framework. Keep the same target for restore and rebuild.
        string[] command = plan.AssemblyName is null
            ? ["dotnet", "msbuild", plan.Project, "-restore", "-target:Rebuild", .. selected]
            : ["dotnet", "build", plan.Project, .. selected];
        Run(command, Path.GetDirectoryName(plan.Project),
            progress: "Building " + Path.GetFileName(plan.Project) + " " +
                string.Join(' ', plan.Properties.Select(pair => pair.Key + "=" + pair.Value)));
        foreach (var target in outputs)
        {
            var assembly = Path.Combine(output, target.Key);
            if (!File.Exists(assembly))
            {
                FailBuild(target, $"The build wrote no {target.Key} to {CliPaths.Display(output)}.");
                continue;
            }
            foreach (var row in target)
            {
                row.BuildStatus = "built";
                row.Assembly = assembly;
            }
        }
    }

    /// <summary>Extracts every row that has an assembly; a failed extraction fails only its own row.</summary>
    static void ExtractGateRows(IEnumerable<GateRow> rows)
    {
        var ready = rows.Where(row => !row.Failed).ToArray();
        foreach (var row in ready)
            row.Extraction = new(row.Assembly!, row.Method, row.Output, row.ExtractionProfile, row.InitializedTypes,
                row.TypeArguments, row.Imports, row.References);
        Extract(ready);

        // A batch that fails as a whole, as when an input changed while it ran, is retried per row.
        static void Extract(GateRow[] batch)
        {
            if (batch.Length == 0) return;
            ExtractionRejection?[] errors;
            try { errors = ExtractEach([.. batch.Select(row => row.Extraction!)]); }
            catch (InvalidOperationException error)
                when (batch.Length > 1 && !ProcessInitFailures.IsFailureMessage(error.Message))
            {
                foreach (var row in batch) Extract([row]);
                return;
            }
            catch (InvalidOperationException error)
            {
                errors = [.. Enumerable.Repeat(new ExtractionRejection(error.Message, null), batch.Length)];
            }
            foreach (var (row, error) in batch.Zip(errors))
            {
                row.ExtractionStatus = error is null ? "extracted" : "failed";
                if (error is null) continue;
                row.UnsupportedRequest = error.unsupportedRequest;
                row.Fail("extraction", error.message);
            }
        }
    }

    /// <summary>Fails `row` unless its program relates to its base row's as the manifest says.</summary>
    static void CompareGateProgram(GateRow row, GateRow origin, Func<string, TemplateEmitter.Variant> input)
    {
        try
        {
            if (origin.Failed)
                throw new InvalidDataException($"The extraction of {origin.Name} is unavailable: {origin.Stage} " +
                    "failed.");
            var relation = ProgramRelation(input(origin.Output), input(row.Output));
            if (relation != row.ExpectedProgram)
                throw new InvalidDataException($"Expected the program to be {row.ExpectedProgram} with respect " +
                    $"to {origin.Variant}, but it is {relation}.");
            row.ProgramStatus = "passed";
        }
        catch (Exception error) when (error is IOException or InvalidDataException or InvalidOperationException)
        {
            row.ProgramStatus = "failed";
            row.Fail("program comparison", error.Message);
        }
    }

    /// <summary>Compare the semantically normalized raw bodies and decoded methods at this profile.</summary>
    static string ProgramRelation(TemplateEmitter.Variant left, TemplateEmitter.Variant right)
    {
        if (left.Methods.Length != right.Methods.Length) return "different";
        for (var index = 0; index < left.Methods.Length; index++)
            if (!left.Methods[index].Opcodes.AsSpan().SequenceEqual(right.Methods[index].Opcodes) ||
                left.ImageRow(index) != right.ImageRow(index))
                return "different";
        var namesMatch = left.Methods.Select(method => method.Identity)
            .SequenceEqual(right.Methods.Select(method => method.Identity), StringComparer.Ordinal);
        if (left.DecoderInputs == right.DecoderInputs) return namesMatch ? "same" : "renamed";

        // An appended CoreLib row has no source definition of its own; its image definition is its raw body.
        var imageChecks = Enumerable.Range(0, left.Methods.Length)
            .Select(index => left.ImageRow(index))
            .OfType<int>()
            .Select(row =>
                $"(Left.constructorImage.methods[{row}]?.map Prod.snd == " +
                $"Right.constructorImage.methods[{row}]?.map Prod.snd)")
            .ToArray();
        static string ProgramExpr(string side, TemplateEmitter.Variant variant)
        {
            var methods = string.Join(", ",
                Enumerable.Range(0, variant.Methods.Length).Select(index => $"{side}.method{index}"));
            var originals = string.Join(", ", Enumerable.Range(0, variant.Methods.Length)
                .Select(index => variant.ImageRow(index) is null ? $"some {side}.method{index}Original" : "none"));
            var closeds = string.Join(", ", Enumerable.Range(0, variant.Methods.Length)
                .Select(index => variant.ImageRow(index) is null ? $"some {side}.method{index}Closed" : "none"));
            return $"{{ methods := [{methods}], originals := [{originals}], closeds := [{closeds}] }}";
        }
        var size = Math.Max(left.Methods.Max(method => method.Opcodes.Length),
            right.Methods.Max(method => method.Opcodes.Length));
        const string marker = "Gate bodies equal: ";
        var imageCheckExpr = imageChecks.Length == 0
            ? "true"
            : $"[{string.Join(",\n  ", imageChecks)}].all id";
        var query = $$"""
            import CIL.Extraction.TemplateCode
            import CIL.Extraction.Translation
            import CIL.Extraction.GateComparison
            {{(left.ImageRows > 0 ? "import CIL.Runtime.Net11WinX64.RangeConstructor" : "")}}

            namespace GateComparison
            open CIL
            set_option maxRecDepth {{LeanEmitter.RecursionDepth(size)}}
            namespace Left
            {{left.DecoderInputs}}
            end Left
            namespace Right
            {{right.DecoderInputs}}
            end Right

            private def leftProgram : Extraction.GateComparison.GateProgram :=
              {{ProgramExpr("Left", left)}}
            private def rightProgram : Extraction.GateComparison.GateProgram :=
              {{ProgramExpr("Right", right)}}
            #eval IO.println ("{{marker}}" ++ toString (
              Extraction.GateComparison.gateProgramEqual leftProgram rightProgram &&
              {{imageCheckExpr}}))
            end GateComparison
            """;
        using var verifier = new Program();
        var session = verifier.Library(CommonInputs());
        var probe = Path.Combine(session, "GateComparison.lean");
        File.WriteAllText(probe, query);
        var answer = Run([verifier.LeanExecutable, probe], cwd: session, leanPath: verifier.SessionLeanPath(session));
        var result = answer.Split('\n', StringSplitOptions.TrimEntries).Single(line => line.StartsWith(marker,
            StringComparison.Ordinal));
        return result[marker.Length..] switch
        {
            "true" => namesMatch ? "same" : "renamed",
            "false" => "different",
            _ => throw new InvalidDataException("Lean returned an invalid gate comparison.")
        };
    }

    /// <summary>
    /// The result of `row`: its verdict, its proof's outcome, its refutation's when it has one, and how its
    /// statement relates to production's. A statement that fails to match fails a variant whose legs all passed,
    /// at its own stage. An `unchanged` variant passes on its program comparison alone.
    /// </summary>
    static GateResult GateOutcome(GateRow row, bool checkOnly, (int? Refutation, int Proof)? index,
        BatchResult[] results, (GateStatement? Statement, string? Error) statement, Report? report,
        string? proofRoot = null)
    {
        var assumed = report?.assumedContracts;
        if (index is not { } requested)
        {
            var unchanged = row.Expect == "unchanged" && !row.Failed;
            var failure = row.Failed && row.Error is not null && FailureReports.IsProcessInitFailure(row.Error)
                ? FailureReports.Classify(row.Stage!, row.Error, null, row.Theorem, row.Proof, row.Output, proofRoot)
                : null;
            // A failed extraction may have left an earlier identity.json. Never attribute it to this request.
            if (failure is null && row.UnsupportedRequest is { } rerun)
                failure = new(1, FailureReports.UnsupportedExtraction, null, "extraction", row.Theorem, null,
                    row.Proof, row.Output, null, null, null, null, [], row.Error!, rerun);
            return new(row.Name, row.Output, row.Proof, row.Theorem, checkOnly && !unchanged ? "checked" : row.Expect,
                unchanged ? "unchanged" : "failed", unchanged ? "program comparison" : row.Stage!, row.Error, null,
                null, failure, 0, row.Gate, row.Profile, row.Variant, row.BuildStatus, row.ExtractionStatus,
                row.ProgramStatus, null, null);
        }
        var proof = results[requested.Proof];
        var refutation = requested.Refutation is { } at ? results[at] : null;
        var passed = proof.status != "failed" && refutation?.status is null or "verified";
        var mismatch = passed && statement.Error is not null;
        var expect = checkOnly ? "checked" : row.Expect;
        var status = !passed || mismatch ? "failed" : expect == "verified" && assumed is { Length: > 0 }
            ? VerifiedAssuming : expect;
        // A rejected variant's certificate belongs to its refutation. Compilation and program comparison
        // establish no theorem, and an independent statement makes no claim about the production contract.
        var identity = status is "verified" or VerifiedAssuming or "rejected" && report is not null
            ? VerifiedIdentity(proof.output, report) : default;
        GateCandidate? candidate = null;
        if (identity.ValueKind == JsonValueKind.Object &&
            (row.Variant == "production" || statement.Statement?.status == "same"))
            candidate = new(identity.GetProperty("entry").GetString()!, report!.assemblySha256,
                report.identitySha256, identity.GetProperty("profile").Clone());
        return new(row.Name, proof.output, proof.proof, proof.theorem, expect, status,
            mismatch ? StatementIdentityStage : proof.stage,
            mismatch ? statement.Error : proof.error, proof.axioms, proof.libraryBuild, proof.failure,
            proof.elapsedSeconds, row.Gate, row.Profile, row.Variant, row.BuildStatus, row.ExtractionStatus,
            row.ProgramStatus, refutation is null ? null : new(refutation.proof, refutation.theorem, refutation.status,
                refutation.stage, refutation.error, refutation.axioms, refutation.failure), statement.Statement,
            status == VerifiedAssuming ? LocalAssumptions(identity, report!) : null,
            status == "verified" && row.Variant == "production" && report is not null
                ? ProvedContract(identity, report) : null,
            passed && !mismatch && !checkOnly ? row.Pin : null,
            status == "verified" ? report?.statementIdentity?.nonVacuity : null,
            status is "verified" or VerifiedAssuming ? ImportAssurance(report) : null, candidate);
    }

    /// <summary>The exact extraction the theorem was checked against, including its contract sources.</summary>
    static JsonElement VerifiedIdentity(string output, Report report)
    {
        var identity = ReadIdentity(output);
        if (ContentKey(identity.GetRawText()) != report.identitySha256)
            throw new InvalidDataException("Extraction identity changed after verification: " +
                CliPaths.Display(output));
        return identity;
    }

    /// <summary>
    /// The complete set of local premises. A published or interface slot requires a separate justification,
    /// so a caller combining either with a local premise stays conditional.
    /// </summary>
    static GateContract[]? LocalAssumptions(JsonElement identity, Report report)
    {
        if (AssumedModules(identity) is not { } staged || report.libraryKey is not { } library ||
            report.localContractDigests is not { } digests) return null;
        var slots = ImportSlots(identity);
        if (slots.Length == 0 || slots.Any(slot => !slot.TryGetProperty("local", out _) ||
            !digests.ContainsKey(slot.GetProperty("contractConstant").GetString()!))) return null;
        var pins = Pins(identity);
        var profile = ProfileDigest(identity);
        GateContract[] local = [.. slots.Select(slot =>
        {
            var method = slot.GetProperty("local");
            var constant = slot.GetProperty("contractConstant").GetString()!;
            return new GateContract(slot.GetProperty("identity").GetString()!,
                slot.GetProperty("implementationSha256").GetString()!, method.GetProperty("token").GetInt32(),
                slot.GetProperty("profile").GetString()!, constant,
                slot.GetProperty("contractKind").Deserialize<ContractKind>(), staged.Sha256, staged.Digest,
                profile, library, digests[constant], pins, method.GetProperty("dispatched").GetBoolean());
        })];
        return report.assumedContracts!.All(contract => local.Any(own => own.identity == contract.Identity))
            ? local : null;
    }

    /// <summary>
    /// The SHA-256 of the assumed-contracts file an extraction staged, the modules it declares, and a digest of
    /// their names and source hashes; null when it staged none.
    /// </summary>
    static (string Sha256, string[] Modules, string Digest)? AssumedModules(JsonElement identity)
    {
        if (!identity.TryGetProperty("assumedContractsFile", out var file)) return null;
        string[] modules = [.. file.GetProperty("modules").EnumerateArray().Select(name => name.GetString()!)
            .Order(StringComparer.Ordinal)];
        var hashes = identity.GetProperty("importModules");
        return (file.GetProperty("sha256").GetString()!, modules, ContentKey(string.Join("\n", modules.Select(name =>
            name + "=" + hashes.GetProperty(name).GetString()))));
    }

    /// <summary>
    /// A verified production proof of an unconditional contract on its own entry. Only an audited constant
    /// declared by the assumed-contracts file can match a caller, even if the proof defines a similar contract.
    /// </summary>
    static GateContract? ProvedContract(JsonElement identity, Report report)
    {
        if (report.statementIdentity?.holds is not
            { entryContract: { } named, program: ExtractedProgram, method: 0, usesImports: false } claim ||
            report.initializedTypes is { Length: > 0 } || report.staticValues is { Length: > 0 } ||
            report.opaqueStaticValues is { Length: > 0 } || report.initializationAssumptions is { Length: > 0 })
            return null;
        ContractKind? kind = claim.contract switch
        {
            "CIL.Safety.MethodContract.Holds" => ContractKind.Method,
            "CIL.Safety.OutcomeContract.Holds" => ContractKind.Outcome,
            _ => null
        };
        if (kind is null) return null;
        if (AssumedModules(identity) is not { } staged || !staged.Modules.Contains(named.source) ||
            report.libraryKey is not { } library ||
            report.localContractDigests?.GetValueOrDefault(named.constant) is not { } digest ||
            identity.GetProperty("entryTypeArguments").GetArrayLength() != 0)
            return null;
        // Without import slots the checked links stay inside the callee. Typed catches and
        // finally clauses admitted by ExceptionClauses.Validate preserve that closure.
        if (ImportSlots(identity).Length != 0) return null;
        var entry = identity.GetProperty("methods")[0];
        return new(identity.GetProperty("assemblyIdentity").GetString() + "::" +
            identity.GetProperty("entryDefinition").GetString(), identity.GetProperty("assemblySha256").GetString()!,
            entry.GetProperty("token").GetInt32(), identity.GetProperty("profile").GetProperty("Name").GetString()!,
            named.constant, kind.Value, staged.Sha256, staged.Digest, ProfileDigest(identity), library, digest,
            Pins(identity));
    }

    /// <summary>The selected assembly and all references as sorted identity and SHA-256 pairs.</summary>
    static string[] Pins(JsonElement identity) =>
    [
        .. identity.GetProperty("references").EnumerateArray()
            .Select(reference => reference.GetProperty("assemblyIdentity").GetString() + "=" +
                reference.GetProperty("sha256").GetString())
            .Append(identity.GetProperty("assemblyIdentity").GetString() + "=" +
                identity.GetProperty("assemblySha256").GetString())
            .Order(StringComparer.Ordinal)
    ];

    /// <summary>A digest of the whole feature profile an extraction recorded, not only its free-text name.</summary>
    static string ProfileDigest(JsonElement identity) =>
        ContentKey(JsonSerializer.Serialize(identity.GetProperty("profile")));

    /// <summary>
    /// Recompute composition from verified production proofs across all plan groups. Only closed leaves
    /// discharge callers. A composed row still has import slots, so chains and cycles cannot prove themselves.
    /// </summary>
    static GateResult[] Compose(GateResult[] rows)
    {
        var proved = rows.Where(row => row.status == "verified" && row.variant == "production" &&
                row.proves is not null)
            .Select(row => row.proves!).ToLookup(proof => (proof.implementationSha256, proof.token));
        bool Covered(GateContract assumed) => !assumed.dispatched &&
            proved[(assumed.implementationSha256, assumed.token)].Any(proof => Discharges(proof, assumed));
        return [.. rows.Select(row =>
        {
            var status = row.status;
            if (status is VerifiedAssuming or VerifiedComposed)
                status = row.assumes is { Length: > 0 } && row.assumes.All(Covered)
                    ? VerifiedComposed : VerifiedAssuming;
            // Shard summaries may predate this field or have seen a different set of proofs.
            var assurance = row.importAssurance;
            if (assurance is not { published: not null, assumed: not null } ||
                status is not ("verified" or VerifiedAssuming or VerifiedComposed) ||
                (assurance.assumed.Length == 0) != (status == "verified"))
                assurance = null;
            else if (assurance.locallyComposed != (status == VerifiedComposed))
                assurance = assurance with { locallyComposed = status == VerifiedComposed };
            return row with { status = status, importAssurance = assurance };
        })];
    }

    /// <summary>
    /// Whether <paramref name="proof"/> states the assumed contract of the same method and the caller pins every
    /// assembly the proof was extracted from, with the same SHA-256.
    /// </summary>
    static bool Discharges(GateContract proof, GateContract assumed) =>
        Sha256Text(proof.libraryKey) && Sha256Text(proof.closureDigest) &&
        proof.pins is { Length: > 0 } extracted && assumed.pins is { Length: > 0 } linked &&
        proof with { pins = linked } == assumed && extracted.All(linked.Contains);

    /// <summary>
    /// How the statement of `report`, a verified theorem, relates to the statement `T` of `originReport`, the
    /// theorem `origin` names: `T` must state a contract's `Holds` when the theorem `refutes` it, and the kernel
    /// must accept the theorem at that contract's counterexample predicate with `T`'s arguments; otherwise the
    /// kernel must accept it at `T`, in the theorem's own environment. No statement is compared when the theorem
    /// did not verify; its own failure reports why.
    /// </summary>
    static (GateStatement?, string?) CompareStatement(bool refutes, string theorem, string origin, string originStage,
        Report? originReport, Report? report)
    {
        if (report is null) return (null, null);
        var shown = StatementOf(report);
        var expected = originReport?.statementIdentity;
        var identity = report.statementIdentity;
        const string requirement = "an expected rejection needs the refuted theorem to state";
        var reason = originReport is null
            ? $"""{origin} did not verify (stage: {originStage}), so the statement of {theorem
                } has nothing to match."""
            : expected?.term is null
            ? $"""{origin} has no statement to compare: {expected?.termError ?? "none reported"}"""
            : refutes && !StatesContract(expected.term.Value)
            ? $"""{origin} does not state a contract's Holds, so {theorem} has no refutation to state: {
                requirement} {ContractPredicateNames}"""
            : identity?.matches is null ? $"""{theorem} was not compared with the statement of {origin}."""
            : identity.matches == true ? null
            : refutes && report.refutation is null
            ? $"""{theorem} states no counterexample predicate, so it refutes nothing: {identity.mismatch}"""
            : refutes
            ? $"""Refutation {theorem} does not state the counterexample predicate of the contract of {
                origin}, so it refutes another contract: {identity.mismatch}"""
            : $"""{theorem} does not state the statement of {origin}: {identity.mismatch}""";
        var originText = originReport is null ? null : StatementOf(originReport);
        var status = reason is null ? "same" : identity?.matches == false ? "different" : "unavailable";
        var label = refutes ? "Refutation" : "Variant";
        var error = reason is null ? null
            : $"""{reason}{'\n'}  {origin}: {originText ?? "unavailable"}{'\n'}  {label}: {shown}""";
        return (new(status, originText, shown), error);
    }

    static JsonElement ReadIdentity(string output)
    {
        using var identity = JsonDocument.Parse(File.ReadAllText(Path.Combine(output, "identity.json")));
        return identity.RootElement.Clone();
    }

    /// <summary>
    /// Why `theorem`, production's verified theorem, is not a gate's claim about its method, or null when it is.
    /// </summary>
    /// <param name="theorem">The theorem's name, for the message.</param>
    /// <param name="claim">The audited contract claim in the theorem's statement, if any.</param>
    /// <param name="identity">The manifest of the extraction the theorem verified against.</param>
    /// <remarks>
    /// The statement must be a library contract's <c>Holds</c> of the extraction's program at the index of its entry
    /// method, the method the gate names. Otherwise a theorem that verifies, such as a helper lemma or a contract of
    /// a callee, would pass the gate while saying nothing about that method.
    /// </remarks>
    internal static string? GateClaimProblem(string theorem, AuditClaim? claim, JsonElement identity)
    {
        var entry = identity.GetProperty("entry").GetString();
        var methods = identity.GetProperty("methods");
        var subject = $"a gate's theorem states the Holds of a contract ({ContractPredicateNames}) of {
            ExtractedProgram} at the index of {entry}";
        if (claim is null) return $"{theorem} does not state a contract's Holds; {subject}.";
        // Only an extraction with imports generates `Extracted.ImportsHold`; any other premise of that name is the
        // proof author's own and may be unsatisfiable.
        if (claim.usesImports is not { } usesImports)
            return $"{theorem}'s audit did not report whether it holds under an import premise.";
        if (usesImports && ImportSlots(identity).Length == 0)
            return $"{theorem} requires an import premise but the extraction has no imports.";
        if (claim.program != ExtractedProgram)
            return $"{theorem} states {claim.contract} of {
                claim.program ?? "a program that is not a constant"}; {subject}.";
        if (claim.method is not { } index || index < 0 || index >= methods.GetArrayLength())
            return $"{theorem} states {claim.contract} of method {
                claim.method?.ToString() ?? "that is not a numeral"}, which names none of the extraction's {
                methods.GetArrayLength()} methods; {subject}.";
        var signature = methods[index].GetProperty("signature").GetString();
        return index == 0 && signature == entry ? null
            : $"{theorem} states {claim.contract} of method {index}, {signature}; {subject}.";
    }

    const string ContractPredicateNames = "MethodContract.Holds, OutcomeContract.Holds, " +
        "OutcomeContract.HoldsCLR or OutcomeContract.HoldsAtEntryCLR";

    /// <summary>
    /// The library contract predicates, by declaring module and name, that a `rejected` variant refutes.
    /// </summary>
    static readonly (string Module, string Name)[] ContractPredicates =
    [
        ("CIL.Safety.MethodContract", "CIL.Safety.MethodContract.Holds"),
        ("CIL.Safety.OutcomeContract", "CIL.Safety.OutcomeContract.Holds"),
        ("CIL.Safety.RuntimeExceptions", "CIL.Safety.OutcomeContract.HoldsCLR"),
        ("CIL.Runtime.EntryContract", "CIL.Safety.OutcomeContract.HoldsAtEntryCLR")
    ];

    /// <summary>
    /// Whether the audited statement applies a library contract predicate. The walk is linear in the
    /// statement's node count.
    /// </summary>
    internal static bool StatesContract(JsonElement term)
    {
        JsonElement[] nodes = [.. term.GetProperty("nodes").EnumerateArray()];
        var node = nodes[term.GetProperty("root").GetInt32()];
        while (node[0].GetString() == "app") node = nodes[node[1].GetInt32()];
        return node[0].GetString() == "const" && ContractPredicates.Contains((Dotted(node[1]), Dotted(node[2])));
    }

    /// <summary>A name the audit encodes as its components, written with dots.</summary>
    static string Dotted(JsonElement name) => string.Join('.', name.EnumerateArray().Select(part => part.ToString()));

    [GeneratedRegex(@"\A[A-Za-z0-9_.-]+\z")]
    private static partial Regex GateNamePattern { get; }

    static bool SafeGateName(string? name) => name is not (null or "" or "." or "..") && GateNamePattern.IsMatch(name);

    /// <summary>Whether `path` is `directory` or lies under it.</summary>
    static bool Under(string path, string directory)
    {
        var relative = Path.GetRelativePath(directory, path);
        return !Path.IsPathRooted(relative) && relative != ".." &&
            !relative.StartsWith(".." + Path.DirectorySeparatorChar, StringComparison.Ordinal);
    }

    static bool CSharpSource(string path) => Path.GetExtension(path).Equals(".cs", StringComparison.OrdinalIgnoreCase);

    static bool BuildFile(string path)
    {
        var extension = Path.GetExtension(path);
        return extension.Equals(".csproj", StringComparison.OrdinalIgnoreCase) ||
            extension.Equals(".props", StringComparison.OrdinalIgnoreCase) ||
            extension.Equals(".targets", StringComparison.OrdinalIgnoreCase);
    }

    /// <summary>
    /// The extracted rows whose methods a changed path can affect. PDBs only select work, so missing source
    /// information selects the row. Each assembly is read once and closed before the next one.
    /// </summary>
    static HashSet<GateRow> RowsWithChangedMethods(GateRow[] rows, HashSet<string> changed)
    {
        if (changed.Any(BuildFile)) return [.. rows];
        var changesSource = changed.Any(CSharpSource);
        var affected = new HashSet<GateRow>();
        var extracted = new List<(GateRow Row, bool HasReferences, int[] Tokens)>();
        foreach (var row in rows)
        {
            var output = row.Extraction!.Output;
            using var identity = JsonDocument.Parse(File.ReadAllBytes(Path.Combine(output, "identity.json")));
            var manifest = identity.RootElement;
            if (ImportFilesOf(manifest, output).Any(changed.Contains)) affected.Add(row);
            else if (changesSource)
                extracted.Add((row, manifest.GetProperty("references").GetArrayLength() > 0,
                    [.. manifest.GetProperty("methods").EnumerateArray()
                        .Select(method => method.GetProperty("token").GetInt32())]));
        }
        if (extracted.Count == 0) return affected;

        var changedDocuments = new SourceDocumentFilter(changed);
        var declaring = changed.Where(path => CSharpSource(path) &&
            (!File.Exists(path) || InlinedConstantDeclaration.IsMatch(File.ReadAllText(path))))
            .ToHashSet(GatePathComparer);
        foreach (var directory in extracted.GroupBy(entry => Path.GetDirectoryName(entry.Row.Extraction!.Assembly)!))
        {
            if (InlinedConstantChanged(directory.Key, declaring))
            {
                affected.UnionWith(directory.Select(entry => entry.Row));
                continue;
            }
            foreach (var assembly in directory.GroupBy(entry => entry.Row.Extraction!.Assembly))
            {
                using var module = ModuleDefinition.ReadModule(assembly.Key);
                var hasSymbols = Symbols.Read(module, assembly.Key, out _) is not null;
                affected.UnionWith(assembly.Where(entry => !hasSymbols || entry.HasReferences ||
                    entry.Tokens.Any(token => MethodSourceChanged(module, token, changedDocuments)))
                    .Select(entry => entry.Row));
            }
        }
        return affected;
    }

    /// <summary>Whether a method has a sequence point in a changed document, or no source information.</summary>
    static bool MethodSourceChanged(ModuleDefinition module, int token, SourceDocumentFilter changedDocuments)
    {
        if (module.LookupToken(token) is not MethodDefinition { DebugInformation: { HasSequencePoints: true } debug })
            return true;
        var points = debug.SequencePoints.Where(point => !point.IsHidden).ToArray();
        return points.Length == 0 || points.Any(point => changedDocuments.Selects(point.Document.Url));
    }

    /// <summary>Selects the PDB documents that `paths` can name, looking for each document's file once.</summary>
    sealed class SourceDocumentFilter(HashSet<string> paths)
    {
        readonly Dictionary<string, bool> selected = new(StringComparer.Ordinal);

        internal bool Selects(string document)
        {
            if (selected.TryGetValue(document, out var known)) return known;
            // A mapped PDB path may no longer identify the file in this checkout.
            return selected[document] = !Path.IsPathFullyQualified(document) || !File.Exists(document) ||
                paths.Contains(Path.GetFullPath(document));
        }
    }

    /// <summary>
    /// Whether an assembly in `directory` was compiled from one of `declaring`, the changed sources that declare a
    /// value the compiler copies into its users' IL. A method using the value then changed with no sequence point
    /// in that source.
    /// </summary>
    /// <remarks>
    /// Constants, enum members and optional parameter defaults may come from any assembly the extracted one was
    /// compiled against, which need not be among its references. Sources are matched by text, so a comment or
    /// string can only add a selection, and a removed source counts. Only assemblies with a portable PDB, beside
    /// the extracted one or embedded, name their sources.
    /// </remarks>
    static bool InlinedConstantChanged(string directory, HashSet<string> declaring)
    {
        if (declaring.Count == 0) return false;
        var documents = new SourceDocumentFilter(declaring);
        return Directory.EnumerateFiles(directory, "*.dll").Any(path => SourceDocuments(path).Any(documents.Selects));
    }

    /// <summary>A possible constant, enum or optional parameter default in a compiled source.</summary>
    /// <remarks>
    /// A default may follow a comment or an attribute argument holding any punctuation, so every assignment counts.
    /// Ordinary assignments can also select the assembly's gates.
    /// </remarks>
    [GeneratedRegex(@"\b(?:const|enum|DefaultParameterValue(?:Attribute)?)\b|(?<![=!<>])=(?![=>])")]
    private static partial Regex InlinedConstantDeclaration { get; }

    /// <summary>The sources the portable PDB of the assembly at `path`, beside it or embedded, records.</summary>
    static string[] SourceDocuments(string path)
    {
        try
        {
            using var image = new Pe.PEReader(File.OpenRead(path));
            if (!image.HasMetadata) return [];
            var embedded = image.ReadDebugDirectory().FirstOrDefault(entry =>
                entry.Type == Pe.DebugDirectoryEntryType.EmbeddedPortablePdb);
            var pdb = Path.ChangeExtension(path, ".pdb");
            using var provider = embedded.DataSize > 0 ? image.ReadEmbeddedPortablePdbDebugDirectoryData(embedded)
                : File.Exists(pdb) ? Srm.MetadataReaderProvider.FromPortablePdbStream(File.OpenRead(pdb))
                : null;
            if (provider is null) return [];
            var reader = provider.GetMetadataReader();
            return [.. reader.Documents.Select(document => reader.GetString(reader.GetDocument(document).Name))];
        }
        // A native image or a Windows PDB names no portable sources.
        catch (BadImageFormatException) { return []; }
    }

    /// <summary>The sidecars and implementations an extraction bound, directly or through other imports.</summary>
    static IEnumerable<string> ImportFilesOf(JsonElement identity, string output) =>
        new[] { "imports", "importGraph" }
            .SelectMany(key => identity.TryGetProperty(key, out var records) ? records.EnumerateArray() : [])
            .SelectMany(record => new[] { "sidecarPath", "implementationPath" }
                .Select(field => Path.GetFullPath(record.GetProperty(field).GetString()!, output)));
}
