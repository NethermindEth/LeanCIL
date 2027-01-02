using System.Diagnostics;
using System.Security.Cryptography;
using System.Text.Json;
using System.Text.Json.Nodes;
using System.Text.RegularExpressions;
using Nethermind.LeanCIL;

// `leancil watch`: keeps every method extraction that `leancil workspace` recorded in a package current with the C#
// and its proofs verified. Each cycle builds pending projects, refreshes only the extractions whose generated modules
// changed and runs ordinary `leancil verify` for the proofs those or their own sources affect.
partial class Program
{
    internal const string WatchUsage = "Usage: leancil watch [package-directory] [--project project.csproj]... " +
        "[--configuration name] [--once] [--goals] [--format text|json]";

    /// <summary>The cycle's report shape; a change that removes or renames a field increments it.</summary>
    const int WatchSchema = 1;
    const string WatchStateFile = "watch.json";
    const string UnavailableInput = "unavailable";
    static readonly JsonSerializerOptions WatchJson = new(JsonSerializerDefaults.Web);
    static readonly TimeSpan WatchPollInterval = TimeSpan.FromMilliseconds(300);
    // Editors save a burst of files; a cycle starts once the inputs stop changing for this long.
    static readonly TimeSpan WatchSettleInterval = TimeSpan.FromMilliseconds(400);

    /// <summary>
    /// A watch run: `Goals` asks each verification for the goal at every `sorry` and failing tactic.
    /// </summary>
    sealed record WatchSettings(string Root, string[] Projects, string Configuration, bool Once, bool Json,
        bool Goals)
    {
        // A nearer file can appear or expose a parent on deletion. Keep candidates even while absent.
        internal required IReadOnlySet<string> BuildFiles { get; init; }

        /// <summary>A project source or an inherited setting makes the current build stale.</summary>
        internal bool AffectsBuild(string path) => BuildFiles.Contains(path) || (ProjectSource(path) &&
            Projects.Any(project => RelativeBelow(Path.GetDirectoryName(project)!, path) is not null));
    }

    const string EditorConfig = ".editorconfig";
    const string GlobalConfig = ".globalconfig";

    // The host, MSBuild, NuGet and Roslyn search ancestor directories. NuGet accepts three spellings.
    static readonly string[] BuildConfigurationNames =
    [
        "global.json", "Directory.Build.props", "Directory.Build.targets", "Directory.Build.rsp",
        "Directory.Packages.props", "NuGet.Config", "NuGet.config", "nuget.config", EditorConfig, GlobalConfig
    ];

    /// <summary>Build and restore settings in the project directory and its ancestors.</summary>
    static IEnumerable<string> ProjectBuildFiles(string project)
    {
        yield return project + ".user";
        for (var directory = Directory.GetParent(project); directory is not null; directory = directory.Parent)
            foreach (var name in BuildConfigurationNames)
                yield return Path.Combine(directory.FullName, name);
    }

    /// <summary>An MSBuild error: its C# location, compiler code and message.</summary>
    sealed record BuildDiagnostic(string File, int Line, int Column, string Code, string Message);

    /// <summary>
    /// Diagnostics can include absolute paths and depend on PDB metadata outside the editor's sequence points.
    /// Embedded symbols belong to the assembly.
    /// </summary>
    sealed record WatchFailureInputs(string Root, string Assembly, string? AssemblyHash, string? PdbHash)
    {
        internal bool Matches(WatchState previous)
        {
            if (AssemblyHash is null || previous.FailureInputs is not { } saved ||
                !LocationComparer.Equals(Root, saved.Root) || !LocationComparer.Equals(Assembly, saved.Assembly))
                return false;
            if (AssemblyHash == saved.AssemblyHash && PdbHash == saved.PdbHash) return true;
            // A known pc can gain or lose a source location even when the generated modules stay identical.
            static bool HasPosition(JsonArray? records) =>
                records?.Any(item => item?["cil"]?["pc"] is not null) == true;
            return !HasPosition(previous.Failures) && !HasPosition(previous.Goals);
        }
    }

    /// <summary>
    /// What the last verification of a proof checked: the extraction's modules and the proof's sources, by hash,
    /// and its result. Equal inputs make a rerun redundant; a failed build deletes it. `Goals` holds the open
    /// goals of a run that asked for them, null for one that did not. Keep the diagnostics in order
    /// because goals refer to them by index.
    /// </summary>
    sealed record WatchState(string Extracted, string? Symbols, SortedDictionary<string, string> Sources,
        string Status, JsonArray? Goals = null, string? Message = null, string? Certificate = null,
        JsonArray? Failures = null, WatchFailureInputs? FailureInputs = null);

    /// <summary>
    /// One proof's outcome in a cycle: `verified` or `failed` by ordinary verification, `stale` when the build
    /// failed or inputs changed, `missing` when the method no longer extracts, `unverified` without a theorem.
    /// `Rechecked` is false when the earlier result stands. `Goals` is the proof's open
    /// goals under `--goals`, also for a result that stands, and null when they were not read. Only a
    /// fresh verification supplies a report. An unchanged failure carries the saved diagnostics.
    /// </summary>
    sealed record WatchResult(string Status, bool Rechecked, string Method, string Profile, string Module,
        string Proof, string? Theorem, string? Message, JsonNode? Report, JsonArray? Goals = null,
        JsonArray? CachedFailures = null);

    internal static int Watch(string[] args)
    {
        var extractor = Sha(ExtractorPath);
        var settings = ParseWatchSettings(args);
        var root = ReadWatchConfiguration(settings.Root, () => LinkedEditorPackage(settings.Root));
        var editor = Path.Combine(root, EditorSourceDirectory);
        if (EditorSelections(editor).Count == 0)
            throw new InvalidDataException("No method extraction is recorded in " + CliPaths.Display(settings.Root) +
                "; run leancil workspace for each proof first.");
        SortedDictionary<string, string> ReadInputs()
        {
            var current = WatchedInputs(settings, editor);
            if (current.GetValueOrDefault(ExtractorPath) == extractor) return current;
            // This process still executes the loaded tool. Its checks cannot certify a replacement.
            ForgetWatchResults(editor);
            throw new InvalidDataException("The leancil tool changed or is unavailable. Restart leancil watch.");
        }
        var inputs = ReadInputs();
        var preparations = new WatchPreparations();
        var buildPending = settings.Projects.Length > 0;
        for (var cycle = 1; ; cycle++)
        {
            var retry = false;
            try
            {
                var outcome = WatchCycle(settings, editor, cycle, inputs, preparations, ref buildPending);
                if (settings.Once) return outcome.Passed ? 0 : 1;
                retry = outcome.Superseded;
            }
            catch (Exception error) when (cycle > 1 && error is not OutOfMemoryException)
            {
                preparations.Clear();
                Console.Error.WriteLine("Watch cycle " + cycle + " failed: " + error.Message);
            }
            var current = ReadInputs();
            while (!retry && Same(current, inputs))
            {
                Thread.Sleep(WatchPollInterval);
                current = ReadInputs();
            }
            SortedDictionary<string, string> settled;
            do
            {
                settled = current;
                Thread.Sleep(WatchSettleInterval);
                current = ReadInputs();
            }
            while (!Same(current, settled));
            var changed = current.Keys.Union(inputs.Keys).Where(path =>
                !current.TryGetValue(path, out var stamp) || !inputs.TryGetValue(path, out var previous) ||
                stamp != previous).ToArray();
            buildPending |= changed.Any(settings.AffectsBuild);
            inputs = current;
        }
    }

    /// <summary>
    /// A build supplies the assembly and optional symbols for this cycle. A later replacement, even one
    /// preserving size and modification time, must wake the watcher after verification.
    /// </summary>
    static void ReadWatchOutputs(SortedDictionary<string, string> inputs, IEnumerable<EditorSelection> selections)
    {
        // Every recorded spelling needs its own entry in the ordinal input map.
        foreach (var assembly in selections.Select(item => item.AssemblyPath).Distinct(StringComparer.Ordinal))
        {
            ReadWatchFile(inputs, assembly);
            ReadWatchFile(inputs, Path.ChangeExtension(assembly, ".pdb"));
        }
    }

    static void ReadWatchFile(SortedDictionary<string, string> inputs, string path)
    {
        if (!File.Exists(path))
        {
            inputs.Remove(path);
            return;
        }
        try
        {
            const FileShare sharing = FileShare.ReadWrite | FileShare.Delete;
            using var file = File.Open(path, FileMode.Open, FileAccess.Read, sharing);
            inputs[path] = Convert.ToHexStringLower(SHA256.HashData(file));
        }
        catch (Exception error) when (error is IOException or UnauthorizedAccessException)
        {
            // A writer can replace or lock the file between the existence check and the read.
            inputs[path] = UnavailableInput;
        }
    }

    static WatchSettings ParseWatchSettings(string[] args)
    {
        string? root = null;
        string? configuration = null;
        string? format = null;
        var once = false;
        var goals = false;
        var projects = new List<string>();
        for (var index = 0; index < args.Length; index++)
        {
            var option = args[index];
            if (option == "--once" && !once)
            {
                once = true;
                continue;
            }
            if (option == "--goals" && !goals)
            {
                goals = true;
                continue;
            }
            if (!option.StartsWith("--", StringComparison.Ordinal) && root is null)
            {
                root = Path.GetFullPath(option);
                continue;
            }
            if (++index == args.Length || args[index].StartsWith("--", StringComparison.Ordinal))
                throw new ArgumentException("Missing value for " + option + ".\n" + WatchUsage);
            switch (option)
            {
                case "--project":
                    projects.Add(File.Exists(args[index]) ? Path.GetFullPath(args[index])
                        : throw new FileNotFoundException("Project not found: " + args[index]));
                    break;
                case "--configuration" when configuration is null:
                    configuration = args[index];
                    break;
                case "--format" when format is null:
                    format = args[index] is "text" or "json" ? args[index]
                        : throw new ArgumentException("--format takes text or json.");
                    break;
                default:
                    throw new ArgumentException("Unknown or duplicate option: " + option + "\n" + WatchUsage);
            }
        }
        root ??= Directory.GetCurrentDirectory();
        return new(root, [.. projects], configuration ?? "Release", once, format == "json", goals)
        {
            BuildFiles = projects.SelectMany(ProjectBuildFiles).ToHashSet(StringComparer.Ordinal)
        };
    }

    /// <summary>
    /// The projects' C# and MSBuild files, the selections and their binaries, and the package sources.
    /// </summary>
    static SortedDictionary<string, string> WatchedInputs(WatchSettings settings, string editor)
    {
        var stamps = new SortedDictionary<string, string>(StringComparer.Ordinal);
        foreach (var project in settings.Projects)
            foreach (var path in ProjectSources(Path.GetDirectoryName(project)!)) ReadWatchFile(stamps, path);
        foreach (var path in settings.BuildFiles)
            if (!stamps.ContainsKey(path)) ReadWatchFile(stamps, path);
        var selections = EditorSelections(editor);
        foreach (var (key, selection) in selections)
        {
            ReadWatchFile(stamps, Path.Combine(editor, EditorSelectionsDirectory, key, EditorSelectionFile));
            if (selection.ProfilePath is { } profile) ReadWatchFile(stamps, profile);
        }
        foreach (var directory in selections.Values.Select(item => Path.GetDirectoryName(item.AssemblyPath)!)
            .Distinct(LocationComparer).Where(Directory.Exists))
            foreach (var path in Directory.EnumerateFiles(directory, "*.leancil.contracts"))
                ReadWatchFile(stamps, path);
        ReadWatchOutputs(stamps, selections.Values);
        ReadWatchFile(stamps, ExtractorPath);
        foreach (var path in ConsumerSources(settings.Root)) ReadWatchFile(stamps, path);
        return stamps;
    }

    static bool ProjectSource(string path)
    {
        if (CSharpSource(path) || BuildFile(path)) return true;
        var name = Path.GetFileName(path);
        return name is EditorConfig or GlobalConfig ||
            name.Equals("LeanCIL.methods.txt", StringComparison.OrdinalIgnoreCase);
    }

    static IEnumerable<string> ProjectSources(string directory)
    {
        foreach (var path in Directory.EnumerateFiles(directory))
            if (ProjectSource(path)) yield return path;
        foreach (var child in Directory.EnumerateDirectories(directory))
            if (Path.GetFileName(child) is not ("bin" or "obj" or ".git" or ".lake" or ".vs"))
                foreach (var path in ProjectSources(child)) yield return path;
    }

    // A path can contain parentheses. Only the location and error code delimit it on a compiler output line.
    [GeneratedRegex(@"^\s*(?<file>\S.*?)\((?<line>\d+),(?<column>\d+)(?:,\d+,\d+)?\): error " +
        @"(?<code>[A-Za-z]+\d+): (?<message>.*?)(?: \[[^\]]+\])?\s*$")]
    private static partial Regex BuildError { get; }

    /// <summary>Builds each project; the errors of the builds that failed, none when every build succeeded.</summary>
    static BuildDiagnostic[] BuildProjects(WatchSettings settings)
    {
        var diagnostics = new List<BuildDiagnostic>();
        foreach (var project in settings.Projects)
        {
            var build = Execute(["dotnet", "build", project, "-c", settings.Configuration],
                Path.GetDirectoryName(project));
            if (build.Code == 0) continue;
            var errors = build.Stdout.Split(['\r', '\n'], StringSplitOptions.RemoveEmptyEntries)
                .Select(line => BuildError.Match(line)).Where(match => match.Success)
                .Select(match => new BuildDiagnostic(
                    Path.GetFullPath(match.Groups["file"].Value.Trim(), Path.GetDirectoryName(project)!),
                    int.Parse(match.Groups["line"].Value), int.Parse(match.Groups["column"].Value),
                    match.Groups["code"].Value, match.Groups["message"].Value)).Distinct().ToArray();
            diagnostics.AddRange(errors.Length > 0 ? errors
                : [new(project, 0, 0, "MSB", "dotnet build failed (" + build.Code + ")")]);
        }
        return [.. diagnostics];
    }

    /// <summary>The files at a package's root that configure Lake for every proof in it.</summary>
    static readonly string[] LakeConfigurationFiles =
        ["lakefile.toml", "lakefile.lean", "lake-manifest.json", "lean-toolchain"];

    /// <summary>The Lean sources of the package at `root`, found by the module names that can mean them.</summary>
    sealed class PackageModules(string root)
    {
        static string FileName(string relative) => relative[(relative.LastIndexOf('/') + 1)..];

        readonly ILookup<string, (string Path, string Relative)> sources = ConsumerSources(root)
            .Where(path => Path.GetExtension(path) == ".lean")
            .Select(path => (Path: path, Relative: "/" + Path.GetRelativePath(root, path).Replace('\\', '/')))
            .ToLookup(source => FileName(source.Relative), StringComparer.Ordinal);

        /// <summary>
        /// Every package source that an import of the Lean file at `path` can name, so an ambiguous import only widens
        /// the set.
        /// </summary>
        internal IEnumerable<string> ImportedBy(string path)
        {
            foreach (var import in SourceImports(File.ReadAllText(path)).Distinct(StringComparer.Ordinal))
            {
                var module = "/" + ModuleSourcePath(import);
                foreach (var source in sources[FileName(module)])
                    if (source.Relative.EndsWith(module, StringComparison.Ordinal)) yield return source.Path;
            }
        }
    }

    /// <summary>
    /// The proof's sources in the package: the proof, the package sources its imports reach and the Lake
    /// configuration, by path relative to `root` and hash.
    /// </summary>
    static SortedDictionary<string, string> ProofSources(string root, string proof)
    {
        var modules = new PackageModules(root);
        var hashes = new SortedDictionary<string, string>(StringComparer.Ordinal);
        foreach (var name in LakeConfigurationFiles)
            if (File.Exists(Path.Combine(root, name))) hashes[name] = Sha(Path.Combine(root, name));
        var pending = new Queue<string>([proof]);
        while (pending.TryDequeue(out var path))
        {
            var relative = Path.GetRelativePath(root, path).Replace('\\', '/');
            if (hashes.ContainsKey(relative) || !File.Exists(path)) continue;
            hashes[relative] = Sha(path);
            foreach (var source in modules.ImportedBy(path)) pending.Enqueue(source);
        }
        return hashes;
    }

    /// <summary>Where `watch` verifies one proof of a selection: its copy of the extraction and its reports.</summary>
    static string WatchDirectory(string editor, string key, EditorProof proof) =>
        Path.Combine(editor, EditorSelectionsDirectory, key, "proofs",
            ContentKey(proof.Proof + "\n" + proof.Theorem)[..12]);

    // A certificate or state of an extraction that may no longer describe the assembly must not outlive a cycle.
    static void ForgetVerification(string directory)
    {
        if (!Directory.Exists(directory)) return;
        File.Delete(Path.Combine(directory, "verified.json"));
        File.Delete(Path.Combine(directory, WatchStateFile));
    }

    static void ForgetWatchResults(string editor)
    {
        foreach (var (key, selection) in EditorSelections(editor))
            foreach (var proof in selection.Proofs)
                ForgetVerification(WatchDirectory(editor, key, proof));
    }

    /// <summary>Every selection depends on the package configuration, including on the first watch cycle.</summary>
    static T ReadWatchConfiguration<T>(string root, Func<T> read)
    {
        try
        {
            if (!File.Exists(Path.Combine(root, "lake-manifest.json")))
                throw new InvalidDataException(CliPaths.Display(root) + " is no resolved Lake package; " +
                    "run lake update there, or pass the package directory that leancil workspace used.");
            return read();
        }
        catch (Exception error) when (error is not OutOfMemoryException)
        {
            ForgetWatchResults(Path.Combine(root, EditorSourceDirectory));
            throw;
        }
    }

    /// <summary>
    /// A saved consumer root would override single-file verification even when the command omits it.
    /// Replace only the settings of this watch-owned extraction and invalidate the result they described.
    /// </summary>
    static void CheckoutWatchSettings(string directory, string proof, string theorem)
    {
        var path = Path.Combine(directory, "verification.json");
        if (!File.Exists(path)) return;
        var settings = new VerificationSettings(1, Path.GetRelativePath(directory, proof).Replace('\\', '/'), theorem);
        var expected = JsonSerializer.Serialize(settings, Json) + "\n";
        if (File.ReadAllText(path) == expected) return;
        ForgetVerification(directory);
        WriteIfChanged(path, expected);
    }

    /// <summary>A proof's own dependencies and any usable result saved for those dependencies.</summary>
    sealed record WatchProof(EditorProof Proof, string Directory, SortedDictionary<string, string> Sources,
        WatchState? Previous);

    /// <summary>A request with its own extraction identity, verification settings, audit and certificate.</summary>
    sealed record WatchCheck(string Key, EditorSelection Selection, EditorProof Proof, string Directory,
        string? Identity, WatchState State);

    static bool CurrentWatchCertificate(string directory, WatchState previous)
    {
        var certificate = Path.Combine(directory, "verified.json");
        var identity = Path.Combine(directory, "identity.json");
        var source = Path.Combine(directory, "Extracted.lean");
        if (!File.Exists(certificate) || !File.Exists(identity) || !File.Exists(source)) return false;
        var bytes = File.ReadAllBytes(certificate);
        if (Convert.ToHexStringLower(SHA256.HashData(bytes)) != previous.Certificate) return false;
        var report = JsonSerializer.Deserialize<JsonElement>(bytes);
        return report.GetProperty("identitySha256").GetString() == Sha(identity) && previous.Extracted == Sha(source);
    }

    static WatchProof ReadWatchProof(WatchSettings settings, string editor, string key, EditorProof proof,
        EditorFramework? framework, string extractor, WatchFailureInputs failureInputs)
    {
        var directory = WatchDirectory(editor, key, proof);
        var path = Path.GetFullPath(proof.Proof, settings.Root);
        var sources = ProofSources(settings.Root, path);
        sources["watch:extractor"] = extractor;
        if (framework is not null && proof.Theorem is { } theorem)
        {
            sources["checkout:framework"] = framework.Key;
            CheckoutWatchSettings(directory, path, theorem);
        }
        var state = Path.Combine(directory, WatchStateFile);
        var previous = File.Exists(state) ? JsonSerializer.Deserialize<WatchState>(File.ReadAllText(state)) : null;
        if (previous is not null && (!Same(previous.Sources, sources) ||
            (settings.Goals && previous.Goals is null))) previous = null;
        if (previous?.Status == "failed" && !failureInputs.Matches(previous)) previous = null;
        if (previous?.Status == "verified" && !CurrentWatchCertificate(directory, previous)) previous = null;
        return new(proof, directory, sources, previous);
    }

    static bool LockedWatchInput(Exception error)
    {
        const int sharingViolation = 32;
        const int lockViolation = 33;
        return OperatingSystem.IsWindows() && error is IOException &&
            (error.HResult & 0xffff) is sharingViolation or lockViolation;
    }

    /// <summary>
    /// A failed build or an edit during verification makes the cycle stale. Only a superseded cycle
    /// needs another run without waiting for a new edit.
    /// </summary>
    static (bool Passed, bool Superseded) WatchCycle(WatchSettings settings, string editor, int cycle,
        SortedDictionary<string, string> inputs, WatchPreparations preparations, ref bool buildPending)
    {
        var clock = Stopwatch.StartNew();
        var root = settings.Root;
        var selections = EditorSelections(editor);
        preparations.Prune(selections.Keys);
        var results = new List<WatchResult>();
        var buildErrors = buildPending ? BuildProjects(settings) : [];
        if (buildPending) ReadWatchOutputs(inputs, selections.Values);
        // A failed build must block verification on later proof saves until the projects build again.
        buildPending = buildErrors.Length > 0;
        var refreshed = new List<string>();
        var pendingBuild = new List<string>();
        var withoutSymbols = new List<string>();
        var checks = new List<WatchCheck>();
        var prepared = 0;
        var reused = 0;
        bool Superseded() => !Same(inputs, WatchedInputs(settings, editor));

        void DiscardPendingModules()
        {
            if (pendingBuild.Count == 0) return;
            RemoveEditorModules(root, pendingBuild, Console.Error.WriteLine);
            pendingBuild.Clear();
            refreshed.Clear();
        }

        (bool, bool) Stale(bool superseded)
        {
            var message = superseded
                ? "inputs changed during this cycle; check the latest inputs again"
                : "the C# build failed; the proof was not checked against the last good build";
            results.Clear();
            foreach (var (key, selection) in selections)
                foreach (var proof in selection.Proofs)
                {
                    ForgetVerification(WatchDirectory(editor, key, proof));
                    results.Add(WatchOutcome(key, selection, proof, "stale", true, message, null));
                }
            if (superseded) DiscardPendingModules();
            else
            {
                // A failed project build leaves the previous DLL on disk. No selection can use it.
                preparations.Clear();
                RemoveEditorModules(root, selections.Keys, Console.Error.WriteLine);
            }
            PrintWatchCycle(settings, cycle, clock.Elapsed, buildErrors, refreshed, results);
            return (false, superseded);
        }

        try
        {
            if (buildPending) return Stale(false);
            if (inputs.ContainsValue(UnavailableInput) || Superseded()) return Stale(true);
            var framework = ReadWatchConfiguration(root,
                () => IsCheckout(root) ? CheckoutEditorFramework(root) : null);
            var editorBuild = EditorBuildDirectory(root);
            foreach (var (key, selection) in selections)
            {
                var assembly = selection.AssemblyPath;
                var failureInputs = new WatchFailureInputs(root, assembly, inputs.GetValueOrDefault(assembly),
                    inputs.GetValueOrDefault(Path.ChangeExtension(assembly, ".pdb")));
                var proofs = selection.Proofs.Select(proof =>
                    ReadWatchProof(settings, editor, key, proof, framework, inputs[ExtractorPath], failureInputs))
                    .ToArray();
                EditorExtraction extraction;
                try
                {
                    extraction = preparations.Prepare(settings, key, selection, inputs, proofs, out var hit);
                    if (hit) reused++;
                    else prepared++;
                }
                catch (WatchInputsChanged) { return Stale(true); }
                catch (Exception error) when (error is InvalidDataException or InvalidOperationException
                    or ArgumentException or IOException or JsonException)
                {
                    if (Superseded() || LockedWatchInput(error)) return Stale(true);
                    var missing = Rejections.Of(error) == Rejection.Selector;
                    foreach (var proof in selection.Proofs)
                    {
                        ForgetVerification(WatchDirectory(editor, key, proof));
                        results.Add(WatchOutcome(key, selection, proof, missing ? "missing" : "failed", true,
                            (missing ? "the method is no longer in the assembly: " : "extraction failed: ") +
                            error.Message, null));
                    }
                    RemoveEditorModules(root, [key], Console.Error.WriteLine);
                    continue;
                }
                // Lake outputs can outlive their sources, even for an unchanged extraction.
                var hasSymbols = extraction.Names is not null;
                if (!hasSymbols) withoutSymbols.Add(key);
                if (EditorModulesDiffer(editor, key, extraction))
                {
                    pendingBuild.Add(key);
                    refreshed.AddRange(ApplyEditorExtraction(editor, key, extraction, selection));
                }
                else refreshed.AddRange(MissingEditorModules(editorBuild, key, hasSymbols));
                var symbols = extraction.SymbolsHash;
                foreach (var (proof, directory, sources, previous) in proofs)
                {
                    if (previous is not null && previous.Extracted == extraction.SourceHash &&
                        previous.Symbols == symbols)
                    {
                        results.Add(WatchOutcome(key, selection, proof, previous.Status, false,
                            previous.Message, null) with
                        {
                            Goals = settings.Goals ? previous.Goals : null,
                            CachedFailures = previous.Status == "failed" ? previous.Failures : null
                        });
                        continue;
                    }
                    ForgetVerification(directory);
                    string? identity = null;
                    if (proof.Theorem is not null && framework?.EditedSource is null)
                        identity = StageWatchExtraction(directory, extraction);
                    checks.Add(new(key, selection, proof, directory, identity,
                        new(extraction.SourceHash, symbols, sources, "", FailureInputs: failureInputs)));
                }
            }
            if (Superseded()) return Stale(true);
            if (!settings.Once) Console.Error.WriteLine($"Watch cycle {cycle}: prepared {prepared}, reused {reused}");
            RemoveEditorModules(root, withoutSymbols, Console.Error.WriteLine, symbolsOnly: true);
            BuildEditorModules(root, refreshed, framework);
            pendingBuild.Clear();
            // One worker shares a snapshot within a small group. An edit supersedes all later groups.
            var pinned = framework is null && !settings.Goals && !IsScratchPackage(root);
            for (var index = 0; index < checks.Count;)
            {
                if (Superseded()) return Stale(true);
                var pair = pinned && index + 1 < checks.Count &&
                    CanShareWatchSession(root, checks[index], checks[index + 1]);
                var group = checks.GetRange(index, pair ? 2 : 1);
                var outcomes = VerifyWatched(settings, group, framework, cycle);
                if (Superseded()) return Stale(true);
                foreach (var (check, result) in group.Zip(outcomes))
                {
                    SaveWatchResult(check, result);
                    results.Add(result);
                }
                index += group.Count;
            }
            if (Superseded()) return Stale(true);
            return (PrintWatchCycle(settings, cycle, clock.Elapsed, [], refreshed, results), false);
        }
        catch (Exception error) when (error is not OutOfMemoryException)
        {
            if (Superseded()) return Stale(true);
            DiscardPendingModules();
            foreach (var check in checks) ForgetVerification(check.Directory);
            throw;
        }
    }

    /// <summary>Accept only the verifier's result for the private copy prepared for this request.</summary>
    static void SaveWatchResult(WatchCheck check, WatchResult result)
    {
        Directory.CreateDirectory(check.Directory);
        string? digest = null;
        if (result.Status == "verified")
        {
            var bytes = File.ReadAllBytes(Path.Combine(check.Directory, "verified.json"));
            var certificate = JsonSerializer.Deserialize<JsonElement>(bytes);
            if (certificate.GetProperty("identitySha256").GetString() != check.Identity ||
                certificate.GetProperty("theorem").GetString() != check.Proof.Theorem ||
                Sha(Path.Combine(check.Directory, "identity.json")) != check.Identity ||
                Sha(Path.Combine(check.Directory, "Extracted.lean")) != check.State.Extracted)
                throw new InvalidDataException("The verification no longer matches the watched extraction.");
            digest = Convert.ToHexStringLower(SHA256.HashData(bytes));
        }
        var failed = result.Status == "failed";
        var state = check.State with
        {
            Status = result.Status, Goals = result.Goals, Message = result.Message, Certificate = digest,
            Failures = failed ? result.Report?["failures"] as JsonArray : null,
            FailureInputs = failed ? check.State.FailureInputs : null
        };
        WriteIfChanged(Path.Combine(check.Directory, WatchStateFile), JsonSerializer.Serialize(state, Json) + "\n");
    }

    static WatchResult WatchOutcome(string key, EditorSelection selection, EditorProof proof, string status,
        bool rechecked, string? message, JsonNode? report) =>
        new(status, rechecked, selection.Method, selection.Profile, "Extracted." + key, proof.Proof, proof.Theorem,
            message, report);

    /// <summary>Only distinct named proofs with separate outputs can share preparation.</summary>
    static bool CanShareWatchSession(string root, WatchCheck first, WatchCheck second)
    {
        if (first.Identity is null || second.Identity is null) return false;
        var paths = new HashSet<string>(CollidingLocationComparer);
        return paths.Add(ResolvedPath(first.Directory)) && paths.Add(ResolvedPath(second.Directory)) &&
            paths.Add(ResolvedPath(Path.GetFullPath(first.Proof.Proof, root))) &&
            paths.Add(ResolvedPath(Path.GetFullPath(second.Proof.Proof, root)));
    }

    /// <summary>
    /// Pinned proofs share the consumer session. Checkout proofs, scratch packages and goal observations use
    /// ordinary single-file verification. The cycle determines whether these results still apply.
    /// </summary>
    static WatchResult[] VerifyWatched(WatchSettings settings, List<WatchCheck> checks,
        EditorFramework? framework, int cycle)
    {
        void Progress(int index, bool passed)
        {
            if (settings.Once) return;
            var proof = checks[index].Proof;
            var status = passed ? "passed" : "failed";
            Console.Error.WriteLine($"Cycle {cycle}: {proof.Proof} {proof.Theorem} {status} (pending input check)");
        }
        if (checks.Count == 1)
        {
            var result = VerifyWatchProof(settings, checks[0], framework);
            if (result.Status != "unverified") Progress(0, result.Status == "verified");
            return [result];
        }
        var requests = checks.Select(item => new BatchRequest(item.Directory,
            Path.GetFullPath(item.Proof.Proof, settings.Root), item.Proof.Theorem!)).ToArray();
        var reports = VerifyWatchBatch(settings.Root, requests, checks[0].State.Sources["watch:extractor"], Progress);
        return [.. checks.Zip(reports, (check, report) => WatchOutcome(check.Key, check.Selection, check.Proof,
            report?["result"]?.GetValue<string>() == "verified" ? "verified" : "failed", true, null, report))];
    }

    static WatchResult VerifyWatchProof(WatchSettings settings, WatchCheck check, EditorFramework? framework)
    {
        var (key, selection, proof, directory, _, _) = check;
        if (proof.Theorem is null)
            return WatchOutcome(key, selection, proof, "unverified", true,
                "no --theorem was given to leancil workspace; only the editor modules were refreshed", null);
        if (framework?.EditedSource is { } changed)
            return WatchOutcome(key, selection, proof, "failed", true,
                $"The editor uses a local change in {changed}. Restore the bundled sources or rebuild leancil " +
                "from this checkout before verifying its theorems.", null);
        var proofPath = Path.GetFullPath(proof.Proof, settings.Root);
        // Only pinned consumers have a Git dependency on leancil. A checkout is itself the framework.
        string[] root = framework is not null || IsScratchPackage(settings.Root) ? [] : ["--proof-root", settings.Root];
        string[] goals = settings.Goals ? ["--goals"] : [];
        var verified = Execute(["dotnet", ExtractorPath, "verify", directory, "--proof", proofPath,
            "--theorem", proof.Theorem, .. root, "--format", "json", .. goals], settings.Root);
        JsonNode? report;
        try { report = JsonNode.Parse(verified.Stdout); }
        catch (JsonException) { report = null; }
        var status = verified.Code == 0 && report?["result"]?.GetValue<string>() == "verified" ? "verified" : "failed";
        // A run that asked for goals records them, none included, so its result can stand for a later one.
        var open = !settings.Goals ? null : report?["goals"]?.DeepClone() as JsonArray ?? [];
        string? message = null;
        if (status == "failed")
        {
            if (report is null) message = verified.Output.Trim();
            if (framework is not null && CheckoutDependencyAdvice(proofPath) is { } advice)
                message = string.IsNullOrEmpty(message) ? advice : message + "\n" + advice;
        }
        return WatchOutcome(key, selection, proof, status, true, message, report) with { Goals = open };
    }

    // Source imports give advice after a failure. Only the ordinary verifier decides whether the proof checks.
    static string? CheckoutDependencyAdvice(string proof)
    {
        if (!File.Exists(proof)) return null;
        var helper = SourceImports(File.ReadAllText(proof)).FirstOrDefault(module =>
            !IsCertifiedLibraryModule(module) && !SelectionModules.Is(module) &&
            module.Split('.')[0] is not ("Extracted" or "ExtractedSymbols" or "Init" or "Lean" or "Std"));
        return helper is null ? null : $"Checkout verification checks one proof file. Move the definitions from " +
            $"{helper} into this proof or use a consumer package with a pinned leancil dependency.";
    }

    /// <summary>Prints the cycle's report and returns whether every proof verified or names no theorem.</summary>
    static bool PrintWatchCycle(WatchSettings settings, int cycle, TimeSpan elapsed, BuildDiagnostic[] build,
        List<string> refreshed, List<WatchResult> results)
    {
        var passed = results.All(result => result.Status is "verified" or "unverified");
        if (settings.Json)
        {
            Console.WriteLine(new JsonObject
            {
                ["schema"] = WatchSchema,
                ["cycle"] = cycle,
                ["seconds"] = Math.Round(elapsed.TotalSeconds, 3),
                ["passed"] = passed,
                ["build"] = JsonSerializer.SerializeToNode(build, WatchJson),
                ["refreshed"] = JsonSerializer.SerializeToNode(refreshed, WatchJson),
                ["results"] = JsonSerializer.SerializeToNode(results, WatchJson),
            }.ToJsonString());
            Console.Out.Flush();
            return passed;
        }
        Console.WriteLine($"Cycle {cycle} ({elapsed.TotalSeconds:F1}s): " + (build.Length > 0 ? "C# build failed"
            : refreshed.Count == 0 ? "no extraction changed" : "refreshed " + string.Join(", ", refreshed)));
        foreach (var error in build)
            Console.WriteLine($"  {CliPaths.Display(error.File)}({error.Line},{error.Column}): error {error.Code}: " +
                error.Message);
        foreach (var result in results)
        {
            Console.WriteLine($"  {result.Status.ToUpperInvariant()}{(result.Rechecked ? "" : " (unchanged)")} " +
                $"{result.Proof}{(result.Theorem is null ? "" : " " + result.Theorem)} [{result.Module}]");
            foreach (var line in result.Message?.Split('\n') ?? []) Console.WriteLine("    " + line);
            foreach (var failure in result.Report?["failures"] as JsonArray ?? result.CachedFailures ?? [])
            {
                var source = failure?["source"];
                var csharp = failure?["cil"]?["source"];
                var at = source is null ? "" : $"{source["file"]}:{source["line"]}:{source["column"]}: ";
                Console.WriteLine("    " + at +
                    (failure?["message"]?.GetValue<string>() ?? "").Split('\n')[0] +
                    (csharp is null ? "" : $" (C# {csharp["file"]}:{csharp["line"]}:{csharp["column"]})"));
            }
            foreach (var goal in result.Goals ?? [])
                foreach (var line in GoalLines($"{goal?["file"]}:{goal?["line"]}:{goal?["column"]}",
                    $"{goal?["kind"]}", goal?["goal"]?.GetValue<string>() ?? ""))
                    Console.WriteLine(line);
        }
        Console.Out.Flush();
        return passed;
    }
}
