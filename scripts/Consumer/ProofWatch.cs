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
    static readonly JsonSerializerOptions WatchJson = new(JsonSerializerDefaults.Web);
    static readonly TimeSpan WatchPollInterval = TimeSpan.FromMilliseconds(300);
    // Editors save a burst of files; a cycle starts once the inputs stop changing for this long.
    static readonly TimeSpan WatchSettleInterval = TimeSpan.FromMilliseconds(400);

    /// <summary>
    /// A watch run: `Goals` asks each verification for the goal at every `sorry` and failing tactic.
    /// </summary>
    sealed record WatchSettings(string Root, string[] Projects, string Configuration, bool Once, bool Json,
        bool Goals);

    /// <summary>An MSBuild error: its C# location, compiler code and message.</summary>
    sealed record BuildDiagnostic(string File, int Line, int Column, string Code, string Message);

    /// <summary>
    /// What the last verification of a proof checked: the extraction's modules and the proof's sources, by hash,
    /// and its result. Equal inputs make a rerun redundant; a failed build deletes it. `Goals` holds the open
    /// goals of a run that asked for them, null for one that did not.
    /// </summary>
    sealed record WatchState(string Extracted, string? Symbols, SortedDictionary<string, string> Sources,
        string Status, JsonArray? Goals = null, string? Message = null);

    /// <summary>
    /// One proof's outcome in a cycle: `verified` or `failed` by ordinary verification, `stale` when the build
    /// failed or inputs changed, `missing` when the method no longer extracts, `unverified` without a theorem.
    /// `Rechecked` is false when the earlier result stands. `Goals` is the proof's open
    /// goals under `--goals`, also for a result that stands, and null when they were not read.
    /// </summary>
    sealed record WatchResult(string Status, bool Rechecked, string Method, string Profile, string Module,
        string Proof, string? Theorem, string? Message, JsonNode? Report, JsonArray? Goals = null);

    internal static int Watch(string[] args)
    {
        var settings = ParseWatchSettings(args);
        var root = ReadWatchConfiguration(settings.Root, () => LinkedEditorPackage(settings.Root));
        var editor = Path.Combine(root, EditorSourceDirectory);
        if (EditorSelections(editor).Count == 0)
            throw new InvalidDataException("No method extraction is recorded in " + CliPaths.Display(settings.Root) +
                "; run leancil workspace for each proof first.");
        var inputs = WatchedInputs(settings, editor);
        var buildPending = settings.Projects.Length > 0;
        for (var cycle = 1; ; cycle++)
        {
            var retry = false;
            try
            {
                var outcome = WatchCycle(settings, editor, cycle, inputs, ref buildPending);
                if (settings.Once) return outcome.Passed ? 0 : 1;
                retry = outcome.Superseded;
            }
            catch (Exception error) when (cycle > 1 && error is not OutOfMemoryException)
            {
                Console.Error.WriteLine("Watch cycle " + cycle + " failed: " + error.Message);
            }
            var current = WatchedInputs(settings, editor);
            while (!retry && Same(current, inputs))
            {
                Thread.Sleep(WatchPollInterval);
                current = WatchedInputs(settings, editor);
            }
            SortedDictionary<string, string> settled;
            do
            {
                settled = current;
                Thread.Sleep(WatchSettleInterval);
                current = WatchedInputs(settings, editor);
            }
            while (!Same(current, settled));
            var changed = current.Keys.Union(inputs.Keys).Where(path =>
                !current.TryGetValue(path, out var stamp) || !inputs.TryGetValue(path, out var previous) ||
                stamp != previous).ToArray();
            buildPending |= changed.Any(path => ProjectSource(path) && settings.Projects.Any(project =>
                path.StartsWith(Path.GetDirectoryName(project)! + Path.DirectorySeparatorChar,
                    StringComparison.Ordinal)));
            inputs = current;
        }
    }

    /// <summary>
    /// A build supplies the assembly and optional symbols for this cycle. A later replacement, even one
    /// preserving size and modification time, must wake the watcher after verification.
    /// </summary>
    static void ReadWatchOutputs(SortedDictionary<string, string> inputs, IEnumerable<EditorSelection> selections)
    {
        foreach (var assembly in selections.Select(item => Path.GetFullPath(item.Assembly)).Distinct(LocationComparer))
        {
            Read(assembly);
            Read(Path.ChangeExtension(assembly, ".pdb"));
        }

        void Read(string path)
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
                inputs[path] = "unavailable";
            }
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
        return new(root, [.. projects], configuration ?? "Release", once, format == "json", goals);
    }

    /// <summary>
    /// The projects' C# and MSBuild files, the selections and their binaries, and the package sources.
    /// </summary>
    static SortedDictionary<string, string> WatchedInputs(WatchSettings settings, string editor)
    {
        var stamps = new SortedDictionary<string, string>(StringComparer.Ordinal);
        void Add(string path)
        {
            var file = new FileInfo(path);
            if (file.Exists) stamps[file.FullName] = file.Length + ":" + file.LastWriteTimeUtc.Ticks;
        }
        foreach (var project in settings.Projects)
            foreach (var path in ProjectSources(Path.GetDirectoryName(project)!)) Add(path);
        var selections = EditorSelections(editor);
        foreach (var key in selections.Keys)
            Add(Path.Combine(editor, EditorSelectionsDirectory, key, EditorSelectionFile));
        ReadWatchOutputs(stamps, selections.Values);
        foreach (var path in ConsumerSources(settings.Root)) Add(path);
        return stamps;
    }

    static bool ProjectSource(string path) => Path.GetExtension(path) is ".cs" or ".csproj" or ".props" or ".targets";

    static IEnumerable<string> ProjectSources(string directory)
    {
        foreach (var path in Directory.EnumerateFiles(directory))
            if (ProjectSource(path)) yield return path;
        foreach (var child in Directory.EnumerateDirectories(directory))
            if (Path.GetFileName(child) is not ("bin" or "obj" or ".git" or ".lake" or ".vs"))
                foreach (var path in ProjectSources(child)) yield return path;
    }

    // `path(line,column): error CODE: message [project]`, as MSBuild prints compiler errors.
    [GeneratedRegex(@"^\s*(?<file>[^\s(][^(]*)\((?<line>\d+),(?<column>\d+)\): error (?<code>[A-Za-z]+\d+): " +
        @"(?<message>.*?)(?: \[[^\]]+\])?\s*$", RegexOptions.Multiline)]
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
            var errors = BuildError.Matches(build.Stdout).Select(match => new BuildDiagnostic(
                    Path.GetFullPath(match.Groups["file"].Value.Trim(), Path.GetDirectoryName(project)!),
                    int.Parse(match.Groups["line"].Value), int.Parse(match.Groups["column"].Value),
                    match.Groups["code"].Value, match.Groups["message"].Value)).Distinct().ToArray();
            diagnostics.AddRange(errors.Length > 0 ? errors
                : [new(project, 0, 0, "MSB", "dotnet build failed (" + build.Code + ")")]);
        }
        return [.. diagnostics];
    }

    /// <summary>
    /// The proof's sources in the package: the proof, the package sources its imports reach and the Lake
    /// configuration, by path relative to `root` and hash.
    /// </summary>
    static SortedDictionary<string, string> ProofSources(string root, string proof)
    {
        var sources = ConsumerSources(root).Where(path => Path.GetExtension(path) == ".lean")
            .Select(path => (Path: path, Relative: "/" + Path.GetRelativePath(root, path).Replace('\\', '/')))
            .ToArray();
        var hashes = new SortedDictionary<string, string>(StringComparer.Ordinal);
        foreach (var name in new[] { "lakefile.toml", "lakefile.lean", "lake-manifest.json", "lean-toolchain" })
            if (File.Exists(Path.Combine(root, name))) hashes[name] = Sha(Path.Combine(root, name));
        var pending = new Queue<string>([proof]);
        while (pending.TryDequeue(out var path))
        {
            var relative = Path.GetRelativePath(root, path).Replace('\\', '/');
            if (hashes.ContainsKey(relative) || !File.Exists(path)) continue;
            hashes[relative] = Sha(path);
            // Every source a module name could resolve to counts, so an ambiguous import only widens the set.
            foreach (var import in ConsumerSourceImports(File.ReadAllText(path)))
            {
                var module = "/" + import.Replace('.', '/') + ".lean";
                foreach (var source in sources.Where(source =>
                    source.Relative.EndsWith(module, StringComparison.Ordinal)))
                    pending.Enqueue(source.Path);
            }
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
            var editor = Path.Combine(root, EditorSourceDirectory);
            foreach (var (key, selection) in EditorSelections(editor))
                foreach (var proof in selection.Proofs)
                    ForgetVerification(WatchDirectory(editor, key, proof));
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

    /// <summary>
    /// A failed build or an edit during verification makes the cycle stale. Only a superseded cycle
    /// needs another run without waiting for a new edit.
    /// </summary>
    static (bool Passed, bool Superseded) WatchCycle(WatchSettings settings, string editor, int cycle,
        SortedDictionary<string, string> inputs, ref bool buildPending)
    {
        var clock = Stopwatch.StartNew();
        var root = settings.Root;
        var selections = EditorSelections(editor);
        var results = new List<WatchResult>();
        var buildErrors = buildPending ? BuildProjects(settings) : [];
        if (buildPending) ReadWatchOutputs(inputs, selections.Values);
        // A failed build must block verification on later proof saves until the projects build again.
        buildPending = buildErrors.Length > 0;
        var refreshed = new List<string>();
        var scratch = new List<string>();
        var refreshes = new List<(string Key, EditorSelection Selection, string Extraction)>();
        var missingModules = new List<string>();
        bool Superseded() => !Same(inputs, WatchedInputs(settings, editor));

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
            PrintWatchCycle(settings, cycle, clock.Elapsed, buildErrors, refreshed, results);
            return (false, superseded);
        }

        try
        {
            if (buildPending) return Stale(false);
            if (Superseded()) return Stale(true);
            var framework = ReadWatchConfiguration(root,
                () => IsCheckout(root) ? CheckoutEditorFramework(root) : null);
            var checks = new List<(string Key, EditorSelection Selection, EditorProof Proof, string Extraction,
                WatchState State)>();
            foreach (var (key, selection) in selections)
            {
                string extraction;
                try
                {
                    extraction = ExtractEditorSelection(selection);
                    scratch.Add(extraction);
                    if (SelectionModules.Key(ExtractionIdentity.Read(extraction).Root) != key)
                        throw new InvalidDataException("The selection now extracts as another method.");
                }
                catch (Exception error) when (error is InvalidDataException or InvalidOperationException
                    or ArgumentException or IOException)
                {
                    // A proof of a method that no longer extracts must fail at its import, not check the old one.
                    missingModules.Add(key);
                    var missing = Rejections.Of(error) == Rejection.Selector;
                    foreach (var proof in selection.Proofs)
                    {
                        ForgetVerification(WatchDirectory(editor, key, proof));
                        results.Add(WatchOutcome(key, selection, proof, missing ? "missing" : "failed", true,
                            (missing ? "the method is no longer in the assembly: " : "extraction failed: ") +
                            error.Message, null));
                    }
                    continue;
                }
                if (EditorModulesDiffer(editor, key, extraction)) refreshes.Add((key, selection, extraction));
                var symbols = Path.Combine(extraction, "Symbols.lean");
                foreach (var proof in selection.Proofs)
                {
                    var directory = WatchDirectory(editor, key, proof);
                    var path = Path.GetFullPath(proof.Proof, root);
                    var sources = ProofSources(root, path);
                    if (framework is not null && proof.Theorem is { } theorem)
                    {
                        // Imports through Extracted.KEY also depend on framework files outside the proof's imports.
                        sources["checkout:framework"] = framework.Key;
                        CheckoutWatchSettings(directory, path, theorem);
                    }
                    var state = new WatchState(Sha(Path.Combine(extraction, "Extracted.lean")),
                        File.Exists(symbols) ? ContentKey(EditorSymbols(File.ReadAllText(symbols))) : null,
                        sources, "");
                    var statePath = Path.Combine(directory, WatchStateFile);
                    var previous = File.Exists(statePath)
                        ? JsonSerializer.Deserialize<WatchState>(File.ReadAllText(statePath)) : null;
                    // A result recorded without goals does not answer a run that prints them.
                    if (previous is not null && previous.Extracted == state.Extracted &&
                        previous.Symbols == state.Symbols && Same(previous.Sources, state.Sources) &&
                        (!settings.Goals || previous.Goals is not null))
                        results.Add(WatchOutcome(key, selection, proof, previous.Status, false,
                            previous.Message, null) with
                        {
                            Goals = settings.Goals ? previous.Goals : null
                        });
                    else
                    {
                        // A failed editor build must not leave a certificate for earlier inputs.
                        ForgetVerification(directory);
                        checks.Add((key, selection, proof, extraction, state));
                    }
                }
            }
            if (Superseded()) return Stale(true);
            // A retry compares editor source text. Every replacement must reach the corresponding Lake build.
            foreach (var key in missingModules) RemoveEditorModules(editor, key);
            foreach (var (key, selection, extraction) in refreshes)
                refreshed.AddRange(ApplyEditorExtraction(editor, key, extraction, selection));
            BuildEditorModules(root, refreshed, framework);
            refreshes.Clear();
            foreach (var (key, selection, proof, extraction, state) in checks)
            {
                if (Superseded()) return Stale(true);
                var result = VerifyWatched(settings, editor, key, selection, proof, extraction, framework);
                var updated = state with { Status = result.Status, Goals = result.Goals, Message = result.Message };
                WriteIfChanged(Path.Combine(WatchDirectory(editor, key, proof), WatchStateFile),
                    JsonSerializer.Serialize(updated, Json) + "\n");
                results.Add(result);
            }
            if (Superseded()) return Stale(true);
            return (PrintWatchCycle(settings, cycle, clock.Elapsed, [], refreshed, results), false);
        }
        catch (Exception error) when (error is not OutOfMemoryException && Superseded())
        {
            // A replaced assembly can fail per-proof extraction before the verifier returns a report.
            foreach (var (key, _, _) in refreshes) RemoveEditorModules(editor, key);
            return Stale(true);
        }
        finally
        {
            foreach (var directory in scratch) Directory.Delete(directory, true);
        }
    }

    static WatchResult WatchOutcome(string key, EditorSelection selection, EditorProof proof, string status,
        bool rechecked, string? message, JsonNode? report) =>
        new(status, rechecked, selection.Method, selection.Profile, "Extracted." + key, proof.Proof, proof.Theorem,
            message, report);

    /// <summary>Verifies one proof with ordinary `leancil verify` against a copy of the cycle's extraction.</summary>
    static WatchResult VerifyWatched(WatchSettings settings, string editor, string key, EditorSelection selection,
        EditorProof proof, string extraction, EditorFramework? framework)
    {
        var directory = WatchDirectory(editor, key, proof);
        Directory.CreateDirectory(directory);
        if (proof.Theorem is null)
            return WatchOutcome(key, selection, proof, "unverified", true,
                "no --theorem was given to leancil workspace; only the editor modules were refreshed", null);
        if (framework?.EditedSource is { } changed)
            return WatchOutcome(key, selection, proof, "failed", true,
                $"The editor uses a local change in {changed}. Restore the bundled sources or rebuild leancil " +
                "from this checkout before verifying its theorems.", null);
        // A copy of the cycle's extraction would carry assembly paths relative to the scratch directory.
        foreach (var name in new[] { "identity.json", "Extracted.lean", "Symbols.lean" })
            File.Delete(Path.Combine(directory, name));
        ExtractEditorSelection(selection, directory);
        if (Sha(Path.Combine(directory, "Extracted.lean")) != Sha(Path.Combine(extraction, "Extracted.lean")))
            return WatchOutcome(key, selection, proof, "failed", true,
                "the assembly changed during the cycle; the next cycle checks the new build", null);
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
        var helper = ConsumerSourceImports(File.ReadAllText(proof)).FirstOrDefault(module =>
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
            foreach (var failure in result.Report?["failures"]?.AsArray() ?? [])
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
