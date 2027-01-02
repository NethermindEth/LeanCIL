#:include ProofProfiler.cs
#:include ../CI/VerificationRuns.cs
using System.Collections.Concurrent;
using System.Diagnostics;
using System.Globalization;
using System.Runtime.CompilerServices;
using System.Security.Cryptography;
using System.Text;
using System.Text.Json;
using System.Text.RegularExpressions;

// Measures what each proof of a checkout costs to elaborate and compares two measurements.
// Only reproducible measures decide the result; elapsed times are carried for the reader.
internal static partial class ProofCostReport
{
    [GeneratedRegex(@"\A[0-9a-f]{40}\z")]
    private static partial Regex CommitPattern { get; }

    internal const int Schema = 1;
    internal const string ModuleKind = "module";
    internal const string ModuleRow = "(module)";
    internal const string AcceptedFile = "scripts/ProofCost/proof-cost-accepted.json";

    // A regression must exceed both the relative threshold and the measure's absolute floor.
    internal const double DefaultThresholdPercent = 5;

    internal static readonly JsonSerializerOptions Json = new()
    {
        WriteIndented = true, PropertyNamingPolicy = JsonNamingPolicy.CamelCase
    };

    // One measured thing: a declaration, a module, or a fixture row another producer supplies.
    internal sealed record Row(string Group, string Name, string Kind, SortedDictionary<string, long> Measures);

    internal sealed record Unmeasured(string Group, string Reason);

    internal sealed record Measurement(int Schema, string Tree, List<Row> Rows, List<Unmeasured> Unmeasured);

    // A reviewed increase of one measure of one row, bound to the values it was accepted at.
    internal sealed record Accepted(string Group, string Name, string Measure, long From, long To, string Reason);

    // Deciding measures are reproducible and can fail the comparison; the others are only reported.
    // Tolerance is how far a rerun may move the measure; an accepted increase still matches within it.
    internal sealed record Policy(string Measure, string Title, bool Decides, long Floor, long Tolerance = 0);

    internal static readonly Policy[] Policies =
    [
        new("heartbeats", "Heartbeats", Decides: true, Floor: 50_000, Tolerance: 1_000),
        new("oleanBytes", "Olean bytes", Decides: true, Floor: 4_096),
        new("kernelHeartbeats", "Kernel heartbeats", Decides: false, Floor: 0),
        new("proofObjects", "Proof objects", Decides: false, Floor: 0),
        new("sourceLines", "Lines", Decides: false, Floor: 0),
        new("elapsedMs", "Elapsed ms", Decides: false, Floor: 0),
        new("kernelMs", "Kernel ms", Decides: false, Floor: 0)
    ];

    // Ordered by how much attention a row needs, least first.
    internal enum Status { Unchanged, Removed, Added, Decreased, Increased, Accepted, Regression }

    internal sealed record Change(string Group, string Name, string Kind, string Measure, long? Base, long? Head,
        Status Status);

    internal sealed record Comparison(List<Change> Changes, List<string> Failures, List<Accepted> UnusedAccepted,
        Measurement Base, Measurement Head, double ThresholdPercent)
    {
        internal IEnumerable<Change> Regressions => Changes.Where(change => change.Status == Status.Regression);
        internal bool Failed => Failures.Count > 0 || Regressions.Any();
    }

    static Policy? PolicyOf(string measure) => Policies.FirstOrDefault(policy => policy.Measure == measure);

    internal static bool Exceeds(long before, long after, long floor, double thresholdPercent)
    {
        var growth = after - before;
        return growth > floor && growth * 100.0 > before * thresholdPercent;
    }

    // The three fixture roots append a short or full GUID. Other hexadecimal names can be meaningful.
    static string FixtureRoot(string directory)
    {
        var dash = directory.IndexOf('-');
        if (dash < 0) return directory;
        var fixture = directory[..dash];
        var suffix = directory.AsSpan(dash + 1);
        var runId = fixture switch
        {
            "CertificateReuse" => suffix.Length == 8,
            "ConsumerSupportUnion" or "SupportExtractionCache" => suffix.Length == 32,
            _ => false
        };
        return runId && !suffix.ContainsAnyExcept("0123456789abcdef") ? fixture : directory;
    }

    // Keep the run directories in the measurements. A comparison needs one run per fixture on each side.
    static Measurement ComparisonGroups(Measurement data, string side, List<string> failures)
    {
        var directories = new HashSet<string>(StringComparer.Ordinal);
        var roots = new Dictionary<string, string>(StringComparer.Ordinal);
        var names = new Dictionary<string, string>(StringComparer.Ordinal);
        var groups = data.Rows.Select(row => row.Group).Concat(data.Unmeasured.Select(lost => lost.Group));
        foreach (var group in groups.Distinct(StringComparer.Ordinal))
        {
            var slash = group.IndexOf('/');
            var directory = slash < 0 ? group : group[..slash];
            var fixture = FixtureRoot(directory);
            if (directories.Add(directory) && !roots.TryAdd(fixture, directory))
                failures.Add($"{side} measurement has multiple runs of {fixture}: {roots[fixture]} and {directory}");
            if (fixture != directory) names.Add(group, fixture + group[directory.Length..]);
        }
        if (names.Count == 0) return data;
        return data with
        {
            Rows = [.. data.Rows.Select(row =>
                names.TryGetValue(row.Group, out var name) ? row with { Group = name } : row)],
            Unmeasured = [.. data.Unmeasured.Select(lost =>
                names.TryGetValue(lost.Group, out var name) ? lost with { Group = name } : lost)]
        };
    }

    internal static Comparison Compare(Measurement before, Measurement after, IReadOnlyList<Accepted> accepted,
        double thresholdPercent = DefaultThresholdPercent)
    {
        static Dictionary<(string, string), Row> Index(Measurement measurement, List<string> failures, string side)
        {
            var rows = new Dictionary<(string, string), Row>();
            foreach (var row in measurement.Rows)
                if (!rows.TryAdd((row.Group, row.Name), row))
                    failures.Add($"{side} measurement repeats the row {row.Group} {row.Name}");
            return rows;
        }

        var failures = new List<string>();
        before = ComparisonGroups(before, "base", failures);
        after = ComparisonGroups(after, "head", failures);
        var baseRows = Index(before, failures, "base");
        var headRows = Index(after, failures, "head");
        var used = new HashSet<Accepted>();
        var changes = new List<Change>();
        // A module that gained or lost rows grows for that reason, so its totals are then reported only.
        static ILookup<string, string> Members(Measurement measurement) => measurement.Rows
            .Where(row => row.Kind != ModuleKind).ToLookup(row => row.Group, row => row.Name);
        var baseMembers = Members(before);
        var headMembers = Members(after);
        foreach (var key in baseRows.Keys.Union(headRows.Keys).Order())
        {
            baseRows.TryGetValue(key, out var baseRow);
            headRows.TryGetValue(key, out var headRow);
            var kind = (headRow ?? baseRow)!.Kind;
            var comparable = kind != ModuleKind ||
                baseMembers[key.Item1].ToHashSet(StringComparer.Ordinal).SetEquals(headMembers[key.Item1]);
            var measures = (baseRow?.Measures.Keys ?? Enumerable.Empty<string>())
                .Union(headRow?.Measures.Keys ?? Enumerable.Empty<string>()).Order(StringComparer.Ordinal);
            foreach (var measure in measures)
            {
                long? baseValue = baseRow is not null && baseRow.Measures.TryGetValue(measure, out var first)
                    ? first : null;
                long? headValue = headRow is not null && headRow.Measures.TryGetValue(measure, out var second)
                    ? second : null;
                var status = (baseValue, headValue) switch
                {
                    (null, _) => Status.Added,
                    (_, null) => Status.Removed,
                    var (old, current) when current == old => Status.Unchanged,
                    var (old, current) when current < old => Status.Decreased,
                    _ => Status.Increased
                };
                if (status == Status.Increased && comparable && PolicyOf(measure) is { Decides: true } policy &&
                    Exceeds(baseValue!.Value, headValue!.Value, policy.Floor, thresholdPercent))
                {
                    var entry = accepted.FirstOrDefault(entry => entry.Group == key.Item1 && entry.Name == key.Item2 &&
                        entry.Measure == measure && Math.Abs(entry.From - baseValue.Value) <= policy.Tolerance &&
                        headValue <= entry.To + policy.Tolerance);
                    status = entry is null ? Status.Regression : Status.Accepted;
                    if (entry is not null) used.Add(entry);
                }
                changes.Add(new Change(key.Item1, key.Item2, kind, measure, baseValue, headValue, status));
            }
        }
        if (after.Rows.Count == 0) failures.Add("nothing was measured at the head");
        // A proof the base could measure must stay measurable, or its cost goes untracked.
        var baseGroups = before.Rows.Select(row => row.Group).ToHashSet(StringComparer.Ordinal);
        // A refused certificate loses the whole directory, including its required Extracted module.
        foreach (var lost in after.Unmeasured.Where(lost =>
            baseGroups.Contains(lost.Group) || baseGroups.Contains(lost.Group + "/Extracted")))
            failures.Add($"{lost.Group} was measured at the base but not at the head: {lost.Reason}");
        return new Comparison(changes, failures, accepted.Where(entry => !used.Contains(entry)).ToList(), before, after,
            thresholdPercent);
    }

    static string Cell(string value) => value.Replace("&", "&amp;").Replace("<", "&lt;").Replace(">", "&gt;")
        .Replace("|", "\\|").Replace('\n', ' ').Replace('\r', ' ');

    static string Number(long? value) => value is { } number ? number.ToString("N0", CultureInfo.InvariantCulture) : "";

    static string Percent(long? before, long? after) => (before, after) switch
    {
        (null, _) => "new",
        (_, null) => "removed",
        var (old, current) when old == current => "",
        (0, _) => "from 0",
        var (old, current) => Math.Round((current!.Value - old!.Value) * 100.0 / old.Value, 1) switch
        {
            0 => current > old ? "+<0.1%" : "-<0.1%",
            var percent => string.Create(CultureInfo.InvariantCulture, $"{percent:+0.0;-0.0}%")
        }
    };

    static string Mark(Status status) => status switch
    {
        Status.Regression => "**regression**",
        Status.Accepted => "accepted",
        _ => ""
    };

    const int UnchangedRowLimit = 50;
    const int ChangedRowLimit = 400;
    const int NotablePercent = 1;
    const int RegressionLimit = 100;

    // Heartbeats differ by a few units between runs of one tree; such changes are not worth a reader's time.
    static bool Notable(Change change) => change.Status switch
    {
        Status.Unchanged => false,
        Status.Decreased or Status.Increased =>
            Math.Abs(change.Head!.Value - change.Base!.Value) * 100 >= change.Base.Value * NotablePercent,
        _ => true
    };

    // Rows that moved come first, largest growth first; unchanged rows follow by cost.
    static List<IGrouping<(string Group, string Name), Change>> Ordered(IEnumerable<Change> changes,
        string[] columns) => changes.GroupBy(change => (change.Group, change.Name))
        .Where(row => row.Any(change => columns.Contains(change.Measure)))
        .OrderByDescending(row => row.Where(change => PolicyOf(change.Measure) is { Decides: true } && Notable(change))
            .Select(change => change.Status).DefaultIfEmpty().Max())
        .ThenByDescending(row => row.Where(change => PolicyOf(change.Measure) is { Decides: true } && Notable(change))
            .Select(change => Math.Abs((change.Head ?? 0) - (change.Base ?? 0))).DefaultIfEmpty().Max())
        .ThenByDescending(row => row.FirstOrDefault(change => change.Measure == columns[0])?.Head ?? 0)
        .ThenBy(row => row.Key.Group, StringComparer.Ordinal).ThenBy(row => row.Key.Name, StringComparer.Ordinal)
        .ToList();

    static void Table(List<string> lines, string heading, string label, IEnumerable<Change> changes,
        string[] columns)
    {
        var rows = Ordered(changes, columns);
        if (rows.Count == 0) return;
        static bool Moved(IGrouping<(string, string), Change> row, string[] columns) => row.Any(change =>
            columns.Contains(change.Measure) && PolicyOf(change.Measure) is { Decides: true } && Notable(change));
        var moved = rows.Where(row => Moved(row, columns)).ToList();
        var still = rows.Where(row => !Moved(row, columns)).ToList();
        var shown = moved.Take(ChangedRowLimit).Concat(still.Take(UnchangedRowLimit)).ToList();
        lines.AddRange(["", $"### {heading}", "",
            $"{moved.Count} of {rows.Count} changed a deciding measure by {NotablePercent}% or more, or were added " +
            "or removed; they come first. A changed cell is base, head and the change.", ""]);
        lines.Add($"| {label} | " + string.Join(" | ", columns.Select(column => PolicyOf(column)!.Title)) + " | |");
        lines.Add("| --- | " + string.Join(" | ", columns.Select(_ => "---:")) + " | --- |");
        foreach (var row in shown)
        {
            var cells = columns.Select(column => row.FirstOrDefault(change => change.Measure == column) switch
            {
                null => "",
                { Status: Status.Unchanged } change => Number(change.Head),
                { Base: null } change => Number(change.Head) + " new",
                { Head: null } change => Number(change.Base) + " removed",
                var change => $"{Number(change.Base)} -> {Number(change.Head)} ({Percent(change.Base, change.Head)})"
            });
            var marks = row.Select(change => Mark(change.Status)).Where(mark => mark.Length > 0).Distinct();
            var name = row.Key.Name == ModuleRow ? row.Key.Group : $"{row.Key.Group} `{row.Key.Name}`";
            lines.Add($"| {Cell(name)} | {string.Join(" | ", cells)} | {string.Join(", ", marks)} |");
        }
        if (shown.Count < rows.Count)
            lines.AddRange(["", $"{rows.Count - shown.Count} more rows are in the JSON report."]);
    }

    static List<string> UnusedLines(IReadOnlyCollection<Accepted> unused) => unused.Count == 0 ? [] :
    [
        "", "### Accepted increases that matched nothing", "",
        $"These entries of `{AcceptedFile}` no longer apply and can be removed:", "",
        .. unused.Select(entry =>
            $"- {Cell(entry.Group)} `{Cell(entry.Name)}` {entry.Measure} {entry.From:N0} -> {entry.To:N0}")
    ];

    internal static string Markdown(Comparison comparison, string? source = null, string? mergeBase = null,
        string? comparedCommit = null)
    {
        var deciding = Policies.Where(policy => policy.Decides).ToArray();
        var limits = string.Join(" or ", deciding.Select(policy => string.Create(CultureInfo.InvariantCulture,
            $"{policy.Title.ToLowerInvariant()} by more than {comparison.ThresholdPercent:0.##}% and " +
            $"{policy.Floor:N0}")));
        var regressions = comparison.Regressions.ToList();
        var baseline = comparedCommit is null ? "the merge base" : comparedCommit == mergeBase
            ? $"merge base `{mergeBase}`"
            : $"ancestor `{comparedCommit}` of merge base `{mergeBase}`\n\n" +
                "This comparison includes intervening changes on the base branch.";
        var lines = new List<string>
        {
            source is null ? "## Proof cost against the merge base"
                : $"## Proof cost of {Cell(source)} against {baseline}", "",
            $"Base `{comparison.Base.Tree}`, head `{comparison.Head.Tree}`: {comparison.Head.Rows.Count} rows " +
            $"measured at the head, {comparison.Base.Rows.Count} at the base.", "",
            $"A row fails when it grows in {limits}, unless `{AcceptedFile}` accepts that increase. " +
            "A module's totals fail only while it holds the same rows at the base and the head. " +
            "Elapsed times, kernel heartbeats, proof objects and lines are reported and never fail.", "",
            comparison.Failed
                ? $"**Failed:** {regressions.Count} regressions and {comparison.Failures.Count} other failures."
                : comparison.Base.Rows.Count == 0
                    ? "**Not compared:** nothing was measured at the base, so every row is new."
                    : "**Passed:** no deciding measure grew beyond its threshold."
        };
        var baseGroups = comparison.Base.Rows.Select(row => row.Group).ToHashSet(StringComparer.Ordinal);
        var headGroups = comparison.Head.Rows.Select(row => row.Group).ToHashSet(StringComparer.Ordinal);
        var withoutBase = headGroups.Count(group => !baseGroups.Contains(group));
        if (withoutBase > 0 && comparison.Base.Rows.Count > 0)
            lines.AddRange(["", $"{withoutBase} of {headGroups.Count} modules at the head have no rows at the base " +
                "and were not compared."]);
        if (regressions.Count > 0)
        {
            lines.AddRange(["", "### Regressions", "", "| Row | Measure | Base | Head | Change |",
                "| --- | --- | ---: | ---: | ---: |"]);
            var listed = regressions.OrderByDescending(change => change.Head - change.Base).Take(RegressionLimit)
                .ToList();
            foreach (var change in listed)
                lines.Add($"| {Cell(change.Group)} `{Cell(change.Name)}` | {PolicyOf(change.Measure)!.Title} | " +
                    $"{Number(change.Base)} | {Number(change.Head)} | {Percent(change.Base, change.Head)} |");
            if (listed.Count < regressions.Count)
                lines.AddRange(["", $"The largest {listed.Count} are listed; all are in the JSON report."]);
            var entries = listed.Select(change => new Accepted(change.Group, change.Name, change.Measure,
                change.Base!.Value, change.Head!.Value, "why this increase is worth its cost"));
            lines.AddRange(["", $"To accept these increases, add the entries to `{AcceptedFile}` with the reason:",
                "", "```json", JsonSerializer.Serialize(entries, Json), "```"]);
        }
        if (comparison.Failures.Count > 0)
        {
            lines.AddRange(["", "### Failures", ""]);
            lines.AddRange(comparison.Failures.Select(failure => "- " + Cell(failure)));
        }
        var standard = Policies.Select(policy => policy.Measure).ToHashSet(StringComparer.Ordinal);
        Table(lines, "Modules", "Module", comparison.Changes.Where(change => change.Kind == ModuleKind),
            ["heartbeats", "oleanBytes", "sourceLines", "elapsedMs"]);
        Table(lines, "Proofs and declarations", "Declaration", comparison.Changes.Where(change =>
                change.Kind != ModuleKind && standard.Contains(change.Measure)),
            ["heartbeats", "kernelHeartbeats", "proofObjects", "sourceLines", "elapsedMs"]);
        var other = comparison.Changes.Where(change => !standard.Contains(change.Measure)).ToList();
        if (other.Count > 0)
        {
            lines.AddRange(["", "### Other measures", "", "Reported only.", "",
                "| Row | Measure | Base | Head | Change |", "| --- | --- | ---: | ---: | ---: |"]);
            foreach (var change in other.Take(ChangedRowLimit))
                lines.Add($"| {Cell(change.Group)} `{Cell(change.Name)}` | {Cell(change.Measure)} | " +
                    $"{Number(change.Base)} | {Number(change.Head)} | {Percent(change.Base, change.Head)} |");
        }
        foreach (var (side, unmeasured) in new[]
            { ("head", comparison.Head.Unmeasured), ("base", comparison.Base.Unmeasured) })
        {
            if (unmeasured.Count == 0) continue;
            lines.AddRange(["", $"### Not measured at the {side}", ""]);
            lines.AddRange(unmeasured.Select(lost => $"- {Cell(lost.Group)}: {Cell(lost.Reason)}"));
        }
        lines.AddRange(UnusedLines(comparison.UnusedAccepted));
        return string.Join('\n', lines) + "\n";
    }

    // The frontend reports commands in source order; repeated labels are numbered so rows stay distinct.
    internal static List<Row> Rows(string group, JsonElement report, long oleanBytes, long sourceLines)
    {
        var rows = new List<Row>();
        var seen = new Dictionary<string, int>(StringComparer.Ordinal);
        var totals = new SortedDictionary<string, long>(StringComparer.Ordinal);
        foreach (var command in report.GetProperty("commands").EnumerateArray())
        {
            var measures = new SortedDictionary<string, long>(StringComparer.Ordinal);
            foreach (var policy in Policies)
                if (command.TryGetProperty(policy.Measure, out var value) && policy.Measure != "oleanBytes")
                {
                    measures[policy.Measure] = value.GetInt64();
                    if (policy.Measure != "sourceLines")
                        totals[policy.Measure] = totals.GetValueOrDefault(policy.Measure) + value.GetInt64();
                }
            var label = command.GetProperty("label").GetString()!;
            var count = seen[label] = seen.GetValueOrDefault(label) + 1;
            rows.Add(new Row(group, count == 1 ? label : $"{label} #{count}",
                command.GetProperty("kind").GetString()!, measures));
        }
        totals["oleanBytes"] = oleanBytes;
        totals["sourceLines"] = sourceLines;
        rows.Add(new Row(group, ModuleRow, ModuleKind, totals));
        return rows;
    }

    [GeneratedRegex("""(?ms)^\[\[lean_lib\]\][ \t]*\r?$(?<body>.*?)(?=^\[|\z)""")]
    private static partial Regex LibraryTable { get; }

    [GeneratedRegex("""^name[ \t]*=[ \t]*"(?<name>[^"]+)"$""")]
    private static partial Regex LibraryName { get; }

    // Test libraries are the tables that only name a library: no source directory, roots or facets.
    // When `Tests` is declared as a single consolidated library without a root `Tests.lean`, expand it to
    // the checked-in standalone `Tests/*.lean` library modules (excluding standalone scaling/contract scripts
    // and intentionally invalid discovery fixtures).
    internal static string[] TestLibraries(string lakefile, string? tree = null)
    {
        var declared = LibraryTable.Matches(lakefile)
            .Select(table => table.Groups["body"].Value.Split('\n').Select(line => line.Trim())
                .Where(line => line.Length > 0 && !line.StartsWith('#')).ToArray())
            .Where(body => body.Length == 1 && LibraryName.IsMatch(body[0]))
            .Select(body => LibraryName.Match(body[0]).Groups["name"].Value)
            .Where(name => name != "CIL").ToArray();
        if (tree is null || !declared.Contains("Tests", StringComparer.Ordinal) ||
            File.Exists(Path.Combine(tree, "Tests.lean")))
            return declared;
        var expanded = new List<string>();
        foreach (var name in declared)
        {
            if (name != "Tests") { expanded.Add(name); continue; }
            var directory = Path.Combine(tree, "Tests");
            if (!Directory.Exists(directory)) continue;
            var nonLibraryScaling = new HashSet<string>(StringComparer.Ordinal)
            {
                "ArgumentSlotScaling", "AuditKeyScaling", "CallIndexScaling", "CertificateBranchScaling",
                "CertificateFlowScaling", "DispatchScaling", "FeatureLocalScaling",
                "FlowIndexScaling", "HomeEnumerationScaling", "LayoutAccumulationScaling", "LayoutProjectionScaling",
                "ProofCostDiscovery", "RegionScaling", "SnapshotWriteScaling", "StreamingValidationScaling"
            };
            foreach (var file in Directory.EnumerateFiles(directory, "*.lean").Order(StringComparer.Ordinal))
            {
                var stem = Path.GetFileNameWithoutExtension(file);
                if (nonLibraryScaling.Contains(stem)) continue;
                if (Imports(File.ReadAllText(file)).Any(import => import is "Extracted" or "Templates" ||
                    import.StartsWith("Extracted.", StringComparison.Ordinal) ||
                    import.StartsWith("Templates.", StringComparison.Ordinal)))
                    continue;
                expanded.Add("Tests." + stem);
            }
        }
        return [.. expanded];
    }

    [GeneratedRegex("""^(?:(?:public|meta|private)[ \t]+)*import[ \t]+(?:all[ \t]+)?(?<modules>[^-/]+)""")]
    private static partial Regex ImportLine { get; }

    // Imports end at the first command; comments may precede or separate them.
    internal static string[] Imports(string source)
    {
        var modules = new List<string>();
        var inComment = false;
        foreach (var raw in source.Split('\n'))
        {
            var line = raw.Trim();
            if (inComment)
            {
                inComment = !line.Contains("-/", StringComparison.Ordinal);
                continue;
            }
            if (line.Length == 0 || line.StartsWith("--", StringComparison.Ordinal)) continue;
            if (line.StartsWith("/-", StringComparison.Ordinal))
            {
                inComment = !line.Contains("-/", StringComparison.Ordinal);
                continue;
            }
            if (line == "module" || line == "prelude") continue;
            if (ImportLine.Match(line) is not { Success: true } import) break;
            modules.AddRange(import.Groups["modules"].Value
                .Split((char[]?)null, StringSplitOptions.RemoveEmptyEntries));
        }
        return [.. modules];
    }

    internal static (int Code, string Output) Execute(string[] command, string directory,
        IReadOnlyDictionary<string, string>? environment = null)
    {
        var start = new ProcessStartInfo(command[0])
        {
            WorkingDirectory = directory, RedirectStandardOutput = true, RedirectStandardError = true,
            StandardOutputEncoding = Encoding.UTF8, StandardErrorEncoding = Encoding.UTF8,
            UseShellExecute = false, CreateNoWindow = true
        };
        foreach (var argument in command[1..]) start.ArgumentList.Add(argument);
        foreach (var (name, value) in environment ?? new Dictionary<string, string>()) start.Environment[name] = value;
        using var process = Process.Start(start)
            ?? throw new InvalidOperationException("Could not start " + command[0]);
        var output = new StringBuilder();
        void Append(object _, DataReceivedEventArgs data)
        {
            if (data.Data is not null) lock (output) output.AppendLine(data.Data);
        }
        process.OutputDataReceived += Append;
        process.ErrorDataReceived += Append;
        process.BeginOutputReadLine();
        process.BeginErrorReadLine();
        process.WaitForExit();
        return (process.ExitCode, output.ToString());
    }

    static string ProofCostDirectory([CallerFilePath] string path = "") => Path.GetDirectoryName(path)!;

    static string ScriptsDirectory() => Path.GetFullPath(Path.Combine(ProofCostDirectory(), ".."));

    static string Sha(string path) => Convert.ToHexStringLower(SHA256.HashData(File.ReadAllBytes(path)));

    // Lean's first error explains a failure better than whatever line happens to come first.
    static string Diagnostic(int code, string output)
    {
        var lines = output.Split('\n').Select(line => line.Trim()).Where(line => line.Length > 0).ToArray();
        return lines.FirstOrDefault(line => line.Contains("error:", StringComparison.Ordinal)) ?? lines.FirstOrDefault()
            ?? $"lean exited with code {code} and no diagnostic";
    }

    // Each module has one task, and its factory never recurses on the caller's stack.
    internal sealed class ModuleTasks
    {
        readonly ConcurrentDictionary<string, Lazy<Task<string?>>> modules = new(StringComparer.Ordinal);

        internal Task<string?> Get(string module, Func<string, Task<string?>> measure) => modules.GetOrAdd(module,
            name => new Lazy<Task<string?>>(() => Task.Run(() => measure(name)))).Value;
    }

    // Import graphs are checked once before scheduling, so cycles cannot become mutually waiting tasks.
    internal sealed class ModuleImports
    {
        internal sealed record Entry(string[] Imports, string? Failure);

        sealed class Pending(string name, string[] imports)
        {
            internal readonly string Name = name;
            internal readonly string[] Imports = imports;
            internal int Next;
            internal string? Failure;
        }

        readonly Dictionary<string, Entry> resolved = new(StringComparer.Ordinal);

        internal Entry Resolve(string module, Func<string, string[]> read)
        {
            lock (resolved)
            {
                if (resolved.TryGetValue(module, out var known)) return known;
                var pending = new Stack<Pending>();
                var visiting = new HashSet<string>(StringComparer.Ordinal);
                void Push(string name)
                {
                    pending.Push(new Pending(name, read(name)));
                    visiting.Add(name);
                }
                Push(module);
                while (pending.TryPeek(out var current))
                {
                    if (current.Failure is null && current.Next < current.Imports.Length)
                    {
                        var dependency = current.Imports[current.Next];
                        if (resolved.TryGetValue(dependency, out var entry))
                        {
                            current.Failure = entry.Failure;
                            current.Next++;
                        }
                        else if (visiting.Contains(dependency))
                            current.Failure = "import cycle at " + dependency;
                        else Push(dependency);
                    }
                    else
                    {
                        resolved.Add(current.Name, new Entry(current.Imports, current.Failure));
                        visiting.Remove(current.Name);
                        pending.Pop();
                    }
                }
                return resolved[module];
            }
        }
    }

    // Measures the modules of one checkout against one compiled library.
    sealed class Measurer(string tree, string library, string work, int jobs)
    {
        readonly Lazy<Program.ProofProfiler> profiler = new(() => Program.BuildProofProfiler(
            Path.Combine(work, "profiler"), Path.Combine(ScriptsDirectory(), "ProofCost.lean"), tree));
        readonly string shared = Path.Combine(work, "modules");
        readonly SemaphoreSlim slots = new(jobs);
        readonly ModuleTasks modules = new();
        readonly ModuleImports imports = new();
        readonly ConcurrentDictionary<string, Lazy<string[]>> consumerDirectories = new(StringComparer.Ordinal);
        internal readonly ConcurrentBag<Row> Rows = [];
        internal readonly ConcurrentBag<Unmeasured> Lost = [];

        string? TreeSource(string module) =>
            module != "CIL" && !module.StartsWith("CIL.", StringComparison.Ordinal) &&
            Path.Combine(tree, module.Replace('.', Path.DirectorySeparatorChar) + ".lean") is var path &&
            File.Exists(path) ? path : null;

        // Returns why the module could not be measured, or null once its rows and olean exist.
        async Task<string?> Compile(string group, string module, string source, string root,
            string[]? treeImports = null)
        {
            // Queue independent imports together. Only compilation takes one of the worker slots.
            var dependencies = treeImports ?? Imports(File.ReadAllText(source)).Where(import =>
                TreeSource(import) is not null && (root == shared ||
                    !File.Exists(Path.Combine(root, import.Replace('.', Path.DirectorySeparatorChar) + ".olean"))))
                .ToArray();
            var failures = await Task.WhenAll(dependencies.Select(TreeModule));
            for (var i = 0; i < failures.Length; i++)
                if (failures[i] is { } reason)
                    return $"its import {dependencies[i]} was not measured: {reason}";
            var olean = Path.Combine(root, module.Replace('.', Path.DirectorySeparatorChar) + ".olean");
            var report = Path.ChangeExtension(olean, ".cost.json");
            Directory.CreateDirectory(Path.GetDirectoryName(olean)!);
            await slots.WaitAsync();
            try
            {
                var path = string.Join(Path.PathSeparator, new[] { root, shared, library }.Distinct());
                var driver = profiler.Value;
                var environment = new Dictionary<string, string>(driver.Runtime)
                    { ["LEAN_PATH"] = path, ["LEAN_NUM_THREADS"] = "1" };
                var result = await Task.Run(() => Execute([driver.Executable, module, source, report, olean],
                    tree, environment));
                if (result.Code != 0 || !File.Exists(report)) return Diagnostic(result.Code, result.Output);
            }
            finally { slots.Release(); }
            // A module's compiled size is every part Lean wrote for it.
            var bytes = Directory.EnumerateFiles(Path.GetDirectoryName(olean)!, Path.GetFileName(olean) + "*")
                .Sum(part => new FileInfo(part).Length);
            using var parsed = JsonDocument.Parse(File.ReadAllText(report));
            foreach (var row in ProofCostReport.Rows(group, parsed.RootElement, bytes,
                File.ReadLines(source).LongCount()))
                Rows.Add(row);
            return null;
        }

        // A module of the checkout is measured once, however many modules import it.
        internal Task<string?> TreeModule(string module) => modules.Get(module, async name =>
        {
            var dependencies = imports.Resolve(name, dependency => Imports(File.ReadAllText(TreeSource(dependency)!))
                .Where(import => TreeSource(import) is not null).ToArray());
            var reason = dependencies.Failure ??
                await Compile(name, name, TreeSource(name)!, shared, dependencies.Imports);
            if (reason is not null) Lost.Add(new Unmeasured(name, reason));
            return reason;
        });

        // A verified output directory keeps its extraction; its report names the proof it accepted.
        internal async Task Verified(string artifacts, string directory)
        {
            var output = Path.GetRelativePath(artifacts, directory).Replace('\\', '/');
            var stage = Path.Combine(work, "verified", output.Replace('/', Path.DirectorySeparatorChar));
            var certificate = File.ReadAllText(Path.Combine(directory, "verified.json"));
            // A report no default run would accept names no proof this measurement can trust.
            if (Program.CertificateProblem(certificate, Program.BindingMode.Default) is { } problem)
            {
                Lost.Add(new Unmeasured(output, "the report is not a certificate verify accepts: " + problem));
                return;
            }
            Directory.CreateDirectory(stage);
            using var report = JsonDocument.Parse(certificate);
            var proofs = report.RootElement.TryGetProperty("inputs", out var inputs)
                ? inputs.EnumerateObject().Where(input => input.Name.StartsWith("proof:", StringComparison.Ordinal))
                    .Select(input => (Path: input.Name["proof:".Length..], Sha256: input.Value.GetString())).ToArray()
                : [];
            string? unusable = proofs switch
            {
                not [_] => "the report does not name exactly one proof source",
                [var proof] when !File.Exists(proof.Path) => "the proof source no longer exists",
                [var proof] when Sha(proof.Path) != proof.Sha256 => "the proof source changed after verification",
                _ => null
            };
            string[] selected = [];
            if (unusable is null && Imports(File.ReadAllText(proofs[0].Path)).Any(Program.SelectionModules.Is))
            {
                using var identity = JsonDocument.Parse(File.ReadAllText(Path.Combine(directory, "identity.json")));
                selected = Program.SelectionModules.Selected(Imports(File.ReadAllText(proofs[0].Path)),
                    identity.RootElement, proofs[0].Path);
            }
            var sources = new List<(string Module, string? Source)>
            {
                ("Extracted", Path.Combine(directory, "Extracted.lean"))
            };
            sources.AddRange(selected.Where(module => !Program.SelectionModules.IsSymbols(module))
                .Select(module => (module, (string?)null)));
            if (File.Exists(Path.Combine(directory, "Symbols.lean")))
            {
                sources.Add(("ExtractedSymbols", Path.Combine(directory, "Symbols.lean")));
                sources.AddRange(selected.Where(Program.SelectionModules.IsSymbols)
                    .Select(module => (module, (string?)null)));
            }
            if (unusable is null) sources.Add(("Proof", proofs[0].Path));
            else Lost.Add(new Unmeasured($"{output}/Proof", unusable));
            var consumer = inputs.ValueKind == JsonValueKind.Object
                ? inputs.EnumerateObject().Where(input => input.Name.StartsWith("consumer:", StringComparison.Ordinal))
                    .ToDictionary(input => Path.GetFullPath(input.Name["consumer:".Length..]),
                        input => input.Value.GetString(), StringComparer.Ordinal)
                : new Dictionary<string, string?>(StringComparer.Ordinal);
            string[] directories = [];
            string? consumerFailure = null;
            if (unusable is null && consumer.Count > 0)
            {
                try
                {
                    var settings = inputs.EnumerateObject().Single(input =>
                        input.Name.StartsWith("settings:", StringComparison.Ordinal));
                    var settingsPath = settings.Name["settings:".Length..];
                    if (Sha(settingsPath) != settings.Value.GetString())
                        throw new InvalidDataException("verification settings changed after verification");
                    using var configuration = JsonDocument.Parse(File.ReadAllText(settingsPath));
                    var root = Path.GetFullPath(configuration.RootElement.GetProperty("proofRoot").GetString()!,
                        Path.GetDirectoryName(settingsPath)!);
                    foreach (var (path, digest) in consumer.Where(input => Path.GetFileName(input.Key) is
                        "lakefile.toml" or "lakefile.lean" or "lake-manifest.json" or "lean-toolchain"))
                        if (!File.Exists(path) || Sha(path) != digest)
                            throw new InvalidDataException(
                                "consumer configuration changed after verification: " + path);
                    directories = consumerDirectories.GetOrAdd(root, path => new Lazy<string[]>(() =>
                        Program.ConsumerSourceDirectories(path, [path]))).Value;
                }
                catch (Exception error) when (error is IOException or InvalidDataException or
                    InvalidOperationException or ArgumentException)
                {
                    consumerFailure = error.Message;
                }
            }
            var stagedModules = new HashSet<string>(StringComparer.Ordinal);
            var visiting = new HashSet<string>(StringComparer.Ordinal);
            async Task<string?> Support(string module)
            {
                if (stagedModules.Contains(module) || module is "CIL" or "Init" or "Lean" or "Std" ||
                    module.StartsWith("CIL.", StringComparison.Ordinal) ||
                    module.StartsWith("Init.", StringComparison.Ordinal) ||
                    module.StartsWith("Lean.", StringComparison.Ordinal) ||
                    module.StartsWith("Std.", StringComparison.Ordinal)) return null;
                var relative = module.Replace('.', Path.DirectorySeparatorChar) + ".lean";
                var source = directories.Select(path => Path.GetFullPath(Path.Combine(path, relative)))
                    .FirstOrDefault(File.Exists);
                if (source is null) return null;
                if (!consumer.TryGetValue(source, out var digest) || Sha(source) != digest)
                    return "consumer source is absent from verified inputs or changed: " + source;
                if (!visiting.Add(module)) return "consumer import cycle at " + module;
                foreach (var import in Imports(File.ReadAllText(source)))
                    if (await Support(import) is { } reason) return reason;
                var staged = Path.Combine(stage, relative);
                Directory.CreateDirectory(Path.GetDirectoryName(staged)!);
                File.Copy(source, staged, true);
                var failure = await Compile($"{output}/{module}", module, staged, stage);
                visiting.Remove(module);
                if (failure is not null) Lost.Add(new Unmeasured($"{output}/{module}", failure));
                else stagedModules.Add(module);
                return failure;
            }
            // Each module is its own group; one that fails takes the modules after it with it.
            string? blocked = null;
            foreach (var (module, source) in sources)
            {
                var staged = Path.Combine(stage, module.Replace('.', Path.DirectorySeparatorChar) + ".lean");
                Directory.CreateDirectory(Path.GetDirectoryName(staged)!);
                if (source is null) File.WriteAllText(staged, Program.SelectionModules.Source(module));
                else File.Copy(source, staged, true);
                string? reason = blocked;
                if (reason is null && module == "Proof")
                {
                    reason = consumerFailure;
                    foreach (var import in Imports(File.ReadAllText(staged)))
                        if (reason is null) reason = await Support(import);
                }
                reason ??= await Compile($"{output}/{module}", module, staged, stage);
                if (reason is null) stagedModules.Add(module);
                if (reason is null) continue;
                Lost.Add(new Unmeasured($"{output}/{module}", reason));
                blocked ??= $"{module} was not measured";
            }
        }
    }

    static string LibraryPath(string tree, string? library)
    {
        const string compiled = ".lake/build/lib/lean";
        var candidates = library is null ? [Path.Combine(tree, compiled)]
            : new[] { library, Path.Combine(library, compiled) };
        return candidates.Select(Path.GetFullPath).FirstOrDefault(path => File.Exists(Path.Combine(path, "CIL.olean")))
            ?? throw new ArgumentException("No compiled CIL library in " + string.Join(" or ", candidates) +
                "; build every CIL module there or pass --library");
    }

    static string OutputPath(string root, string report) =>
        Path.GetRelativePath(root, Path.GetDirectoryName(report)!).Replace('\\', '/');

    // The verified output directories under a root: those holding a report beside their extraction.
    static IEnumerable<string> VerifiedReports(string root) => Directory.Exists(root)
        ? Directory.EnumerateFiles(root, "verified.json", SearchOption.AllDirectories)
            .Where(report => File.Exists(Path.Combine(Path.GetDirectoryName(report)!, "Extracted.lean")))
        : [];

    [GeneratedRegex("^-[0-9a-f]+$")]
    private static partial Regex RunSuffix { get; }

    // The proof suite whose declared directory holds the output, by its path under the artifacts root.
    internal static string? Owner(string output) => VerificationSuites.ProofOutputs
        .Where(suite => suite.Value.Any(owned =>
        {
            if (!output.StartsWith(owned, StringComparison.Ordinal)) return false;
            var rest = output[owned.Length..];
            var name = rest.Split('/')[0];
            return rest.Length == 0 || rest[0] == '/' || RunSuffix.IsMatch(name);
        }))
        .Select(suite => suite.Key).SingleOrDefault();

    // Directories of a suite job that hold the job's inputs and caches, never a suite's outputs.
    static readonly string[] JobDirectories = ["certified-library", "suite-caches", "verification-fixtures"];

    // Why the outputs of one job cannot all be attributed: one a proof suite owns that another member
    // wrote, or one written while a proof suite ran that no proof suite owns. Ownership decides the
    // rows; the member running when the report was written only has to agree with it. Each problem
    // names the proof suite whose rows it would corrupt.
    internal static List<(string Suite, string Problem)> Misattributed(
        IReadOnlyList<VerificationGroupRunner.SuiteRun> runs, IEnumerable<(string Output, DateTime Written)> reports)
    {
        var problems = new List<(string, string)>();
        foreach (var (output, written) in reports.Where(report =>
            !JobDirectories.Contains(report.Output.Split('/')[0])).OrderBy(report => report.Output))
        {
            var writer = runs.LastOrDefault(run => run.StartedAtUtc <= written)?.Suite;
            var owner = Owner(output);
            if (owner is not null && owner != writer)
                problems.Add((owner, $"{output} belongs to {owner} and was written while {writer ?? "no suite"} ran"));
            else if (owner is null && writer is not null && VerificationSuites.ProofSuites.Contains(writer))
                problems.Add((writer, $"{output} was verified by {writer}, which does not declare it in " +
                    "VerificationSuites.ProofOutputs"));
        }
        return problems;
    }

    // `include` chooses among the verified outputs by their path under the artifacts root.
    internal static Measurement Measure(string tree, string? library, string work, bool libraries,
        IReadOnlyList<string> artifacts, IReadOnlyList<string> modules, int jobs, string label,
        Func<string, bool>? include = null)
    {
        tree = Path.GetFullPath(tree);
        work = Path.GetFullPath(work);
        if (Directory.Exists(work)) Directory.Delete(work, true);
        var measurer = new Measurer(tree, LibraryPath(tree, library), work, jobs);
        var tasks = new List<Task>();
        var roots = modules.ToList();
        if (libraries) roots.AddRange(TestLibraries(File.ReadAllText(Path.Combine(tree, "lakefile.toml")), tree));
        foreach (var module in roots.Distinct(StringComparer.Ordinal))
        {
            var source = Path.Combine(tree, module.Replace('.', Path.DirectorySeparatorChar) + ".lean");
            if (File.Exists(source)) tasks.Add(measurer.TreeModule(module));
            else measurer.Lost.Add(new Unmeasured(module, "the checkout has no source for this module"));
        }
        foreach (var root in artifacts.Select(Path.GetFullPath))
        {
            // A suite the tree does not have leaves no outputs, which is a measurement without rows.
            foreach (var report in VerifiedReports(root)
                .Where(report => !Path.GetFullPath(report).StartsWith(work + Path.DirectorySeparatorChar,
                    StringComparison.Ordinal) && (include is null || include(OutputPath(root, report))))
                .Order(StringComparer.Ordinal))
                tasks.Add(measurer.Verified(root, Path.GetDirectoryName(report)!));
        }
        Task.WaitAll([.. tasks]);
        return new Measurement(Schema, label,
            [.. measurer.Rows.OrderBy(row => row.Group, StringComparer.Ordinal)
                .ThenBy(row => row.Kind == ModuleKind ? 1 : 0).ThenBy(row => row.Name, StringComparer.Ordinal)],
            [.. measurer.Lost.OrderBy(lost => lost.Group, StringComparer.Ordinal)]);
    }

    internal const string LibrariesSource = "libraries";

    // What a change needs measured: the test libraries when core library/build inputs changed, and each selected
    // proof suite when core library, extractor, example or Lean proof sources changed.
    internal static string[] Sources(string selectionMatrix, IEnumerable<string> changedPaths)
    {
        var paths = changedPaths as string[] ?? [.. changedPaths];
        using var matrix = JsonDocument.Parse(selectionMatrix);
        var selected = matrix.RootElement.GetProperty("include").EnumerateArray()
            .SelectMany(group => group.GetProperty("suites").EnumerateArray()).Select(suite => suite.GetString())
            .ToHashSet(StringComparer.Ordinal);
        var libraries = VerificationSuites.MeasureLibraries(paths);
        var proofs = VerificationSuites.MeasureProofOutputs(paths);
        return [.. libraries ? [LibrariesSource] : Array.Empty<string>(),
            .. proofs ? VerificationSuites.ProofSuites.Where(selected.Contains) : Array.Empty<string>()];
    }

    internal static Measurement Read(IEnumerable<string> paths)
    {
        var parts = paths.Select(path =>
        {
            var part = JsonSerializer.Deserialize<Measurement>(File.ReadAllText(path), Json)
                ?? throw new InvalidDataException(path + " is not a measurement");
            return part.Schema == Schema ? part
                : throw new InvalidDataException($"{path} has schema {part.Schema}, expected {Schema}");
        }).ToArray();
        return new Measurement(Schema, string.Join(", ", parts.Select(part => part.Tree).Distinct()),
            [.. parts.SelectMany(part => part.Rows)], [.. parts.SelectMany(part => part.Unmeasured)]);
    }

    // The workflow steps that measure a tree; how they call the measurer decides the rows it writes.
    internal static readonly string[] MeasuringSteps =
    [
        "Measure the proof cost of the verified outputs", "Measure the proof cost of the test libraries"
    ];

    // One step of the workflow: its lines from its name to the next step or job.
    internal static string WorkflowStep(string workflow, string name)
    {
        static int Indent(string line) => line.Length - line.TrimStart().Length;
        var lines = workflow.ReplaceLineEndings("\n").Split('\n');
        var start = Array.FindIndex(lines, line => line.Trim() == "- name: " + name);
        if (start < 0) throw new InvalidDataException("The workflow has no step named " + name);
        var end = Array.FindIndex(lines, start + 1, line => line.Trim().Length > 0 &&
            !line.TrimStart().StartsWith('#') && Indent(line) <= Indent(lines[start]));
        return string.Join('\n', lines[start..(end < 0 ? lines.Length : end)]);
    }

    // Rows are comparable only between runs of one measurer: this schema, frontend and row builder,
    // called by the same workflow steps.
    internal static string MeasurerKey(string? workflow = null)
    {
        workflow ??= File.ReadAllText(Path.Combine(ScriptsDirectory(), "..", ".github", "workflows",
            "verification.yml"));
        var verificationSources = Directory.EnumerateFiles(
                Path.Combine(ScriptsDirectory(), "Verification"), "*.cs")
            .Order(StringComparer.Ordinal)
            .Select(Sha);
        return Convert.ToHexStringLower(SHA256.HashData(Encoding.UTF8.GetBytes(
            $"{Schema}\n{Sha(Path.Combine(ScriptsDirectory(), "ProofCost.lean"))}\n" +
            $"{Sha(Path.Combine(ProofCostDirectory(), "ProofCostReport.cs"))}\n" +
            $"{Sha(Path.Combine(ProofCostDirectory(), "ProofProfiler.cs"))}\n" +
            $"{string.Join('\n', verificationSources)}\n" +
            string.Join('\n', MeasuringSteps.Select(step => WorkflowStep(workflow, step))))));
    }

    // The rows one run measured for one commit, by source, for later runs to take as their base.
    internal sealed record Published(int Schema, string Measurer, string Commit,
        SortedDictionary<string, Measurement> Sources);

    static string SourceFile(string directory, string source) => Path.Combine(directory, source + ".json");

    // Each `<source>.json` of the directory that holds rows becomes that source's rows. A source
    // measured without rows is left out, so a pull request reports it as having no published base.
    internal static Published Publish(string rows, string measurer, string commit) =>
        new(Schema, measurer, commit, new(Directory.Exists(rows)
            ? Directory.EnumerateFiles(rows, "*.json").ToDictionary(
                path => Path.GetFileNameWithoutExtension(path), path => Read([path]), StringComparer.Ordinal)
                .Where(source => source.Value.Rows.Count > 0)
                .ToDictionary(source => source.Key, source => source.Value, StringComparer.Ordinal)
            : [], StringComparer.Ordinal));

    // The rows main published for this commit with this measurer, by source: none without a file, or
    // when the file is another measurer's or another commit's. The digest comes from the publisher's
    // job log, never from the file.
    internal static IReadOnlyDictionary<string, Measurement> PublishedRows(string? published, string? sha256,
        string measurer, string commit)
    {
        var none = new Dictionary<string, Measurement>();
        if (published is null) return none;
        if (sha256 is null || Sha(published) != sha256)
            throw new InvalidDataException(published + " does not have the digest its publisher logged");
        var rows = JsonSerializer.Deserialize<Published>(File.ReadAllText(published), Json)
            ?? throw new InvalidDataException(published + " is not a set of published rows");
        return rows.Schema == Schema && rows.Measurer == measurer && rows.Commit == commit ? rows.Sources : none;
    }

    // The checkout includes the synthetic merge commit, its base and ten generations of ancestors.
    internal const int MaximumAncestors = 10;

    internal static string[] ComparisonCommits(string mergeBase, string directory, string? baseBranch)
    {
        if (!CommitPattern.IsMatch(mergeBase))
            throw new ArgumentException("Expected a full merge base commit");
        string[] History(string order)
        {
            var history = Execute(["git", "rev-list", order, $"--max-count={MaximumAncestors + 1}", mergeBase],
                directory);
            var commits = history.Output.Split('\n',
                StringSplitOptions.RemoveEmptyEntries | StringSplitOptions.TrimEntries);
            if (history.Code != 0 || commits.FirstOrDefault() != mergeBase ||
                commits.Any(commit => !CommitPattern.IsMatch(commit)))
                throw new InvalidOperationException("Could not read the history of " + mergeBase);
            return commits;
        }

        var firstParents = History("--first-parent");
        if (baseBranch is null or "" or "main") return firstParents;
        // A stack can merge main through a second parent. Visit descendants before their ancestors
        // and keep any first-parent candidates displaced by the merged history.
        return History("--topo-order").Union(firstParents, StringComparer.Ordinal).ToArray();
    }

    // Each source keeps the first compatible publication. A partial bundle can fill gaps
    // without replacing nearer rows, and an invalid digest still stops the comparison.
    internal static Dictionary<string, (string Commit, Measurement Rows)> NearestRows(
        IEnumerable<string> sources, IEnumerable<string> commits, string measurer,
        Func<string, (string Path, string Digest)?> download)
    {
        var missing = sources.ToHashSet(StringComparer.Ordinal);
        var found = new Dictionary<string, (string, Measurement)>(StringComparer.Ordinal);
        foreach (var commit in commits)
        {
            if (missing.Count == 0) break;
            if (download(commit) is not { } bundle) continue;
            foreach (var (source, rows) in PublishedRows(bundle.Path, bundle.Digest, measurer, commit))
                if (rows.Rows.Count > 0 && missing.Remove(source)) found.Add(source, (commit, rows));
        }
        return found;
    }

    // One comparison per source that has published base rows, where a source without head rows fails.
    internal static List<(string Source, Comparison? Comparison)> Report(IReadOnlyList<string> sources,
        IReadOnlyDictionary<string, Measurement> baseRows, string headRows, IReadOnlyList<Accepted> accepted,
        double thresholdPercent)
    {
        var reports = new List<(string, Comparison?)>();
        foreach (var source in sources)
        {
            var after = SourceFile(headRows, source);
            reports.Add((source, baseRows.TryGetValue(source, out var before)
                ? Compare(before, File.Exists(after) ? Read([after]) : new Measurement(Schema, "not measured", [], []),
                    accepted, thresholdPercent)
                : null));
        }
        return reports;
    }
    static string ComparisonJson(Comparison comparison) => JsonSerializer.Serialize(new
    {
        schema = Schema, comparison.ThresholdPercent, comparison.Failed, comparison.Failures,
        changes = comparison.Changes.Select(change => new
        {
            change.Group, change.Name, change.Kind, change.Measure, change.Base, change.Head,
            status = change.Status.ToString().ToLowerInvariant()
        })
    }, Json) + "\n";

    const string Usage = """
        Usage:
          ProofCost.cs measure --tree <checkout> --output <json> [--library <compiled library>]
              [--libraries] [--module <name>]... [--artifacts <verification outputs>]...
              [--work <directory>] [--jobs <count|auto>] [--label <name>]
          ProofCost.cs measure-suites --tree <checkout> --runs <group runner's suite runs> --output-rows <directory>
              --artifacts <verification outputs> [--library <compiled library>] [--jobs <count|auto>]
          ProofCost.cs compare --base <json>... --head <json>... [--accepted <json>]
              [--threshold-percent <number>] [--markdown <file>] [--output <json>] [--github-summary]
          ProofCost.cs sources --matrix <selection json> [--tree <checkout> --base <commit>] [--output <file>]
          ProofCost.cs publish --rows <directory of <source>.json> --commit <measured commit> --output <json>
          ProofCost.cs report --sources <json array> --merge-base <commit> --head-rows <directory>
              --output <directory> [--accepted <json>] [--published <json> --sha256 <digest> |
              --repository <owner/name> --workflow <file> --downloads <directory>]
              [--threshold-percent <number>] [--github-summary] [--github-output <file>]
        """;

    internal static int Run(string[] args)
    {
        if (args.Length == 0 || args.Contains("--help") || args.Contains("-h"))
        {
            Console.WriteLine(Usage);
            return args.Length == 0 ? 2 : 0;
        }
        var options = new Dictionary<string, List<string>>(StringComparer.Ordinal);
        for (var index = 1; index < args.Length; index++)
        {
            var name = args[index];
            if (!name.StartsWith("--", StringComparison.Ordinal)) throw new ArgumentException(Usage);
            var values = options.TryGetValue(name, out var existing) ? existing : options[name] = [];
            if (name is not ("--libraries" or "--github-summary"))
                values.Add(index + 1 < args.Length ? args[++index] : throw new ArgumentException(Usage));
        }
        string? One(string name) => options.TryGetValue(name, out var values) ? values[^1] : null;
        string Required(string name) => One(name) ?? throw new ArgumentException(name + " is required\n" + Usage);
        IReadOnlyList<string> Many(string name) => options.TryGetValue(name, out var values) ? values : [];
        void Write(string path, string text)
        {
            Directory.CreateDirectory(Path.GetDirectoryName(Path.GetFullPath(path))!);
            File.WriteAllText(path, text);
        }
        void WriteMeasurement(string output, string? work, Func<string, bool>? include)
        {
            var tree = Required("--tree");
            var elapsed = Stopwatch.StartNew();
            var measurement = Measure(tree, One("--library"),
                work ?? Path.ChangeExtension(Path.GetFullPath(output), ".work"),
                options.ContainsKey("--libraries"), Many("--artifacts"), Many("--module"),
                One("--jobs") switch
                {
                    null => Math.Max(1, Environment.ProcessorCount / 2),
                    "auto" => Environment.ProcessorCount,
                    var count => int.Parse(count, CultureInfo.InvariantCulture)
                },
                One("--label") ?? Execute(["git", "rev-parse", "--short=12", "HEAD"], tree).Output.Trim(), include);
            Write(output, JsonSerializer.Serialize(measurement, Json) + "\n");
            foreach (var lost in measurement.Unmeasured)
                Console.Error.WriteLine($"Not measured: {lost.Group}: {lost.Reason}");
            Console.WriteLine($"Measured {measurement.Rows.Count(row => row.Kind == ModuleKind)} modules and " +
                $"{measurement.Rows.Count(row => row.Kind != ModuleKind)} commands in " +
                $"{elapsed.Elapsed.TotalSeconds:F0}s; {measurement.Unmeasured.Count} not measured: {output}");
        }
        List<Accepted> AcceptedIncreases() => One("--accepted") is { } path && File.Exists(path)
            ? JsonSerializer.Deserialize<List<Accepted>>(File.ReadAllText(path), Json) ?? [] : [];
        double Threshold() => double.Parse(One("--threshold-percent") ?? DefaultThresholdPercent.ToString(
            CultureInfo.InvariantCulture), CultureInfo.InvariantCulture);
        void Summarize(string report)
        {
            if (options.ContainsKey("--github-summary") &&
                Environment.GetEnvironmentVariable("GITHUB_STEP_SUMMARY") is { Length: > 0 } summary)
                File.AppendAllText(summary, report);
            Console.Write(report);
        }

        switch (args[0])
        {
            case "measure":
                WriteMeasurement(Required("--output"), One("--work"), null);
                return 0;
            case "measure-suites":
            {
                // Each proof suite that passed is measured over the directories it owns, unless an
                // output of the job shows that its rows would not be its own.
                var runs = JsonSerializer.Deserialize<VerificationGroupRunner.SuiteRun[]>(
                    File.ReadAllText(Required("--runs")), VerificationGroupRunner.Json) ?? [];
                var problems = Misattributed(runs, Many("--artifacts").Select(Path.GetFullPath).SelectMany(root =>
                    VerifiedReports(root).Select(report =>
                        (OutputPath(root, report), File.GetLastWriteTimeUtc(report)))));
                foreach (var (suite, problem) in problems)
                    Console.WriteLine($"::error title=Proof cost of {suite} not measured::{problem}");
                foreach (var run in runs)
                    if (run.ExitCode == 0 && VerificationSuites.ProofSuites.Contains(run.Suite) &&
                        problems.All(problem => problem.Suite != run.Suite))
                        WriteMeasurement(SourceFile(Required("--output-rows"), run.Suite), null,
                            output => Owner(output) == run.Suite);
                return problems.Count > 0 ? 1 : 0;
            }
            case "compare":
            {
                var comparison = Compare(Read(Many("--base")), Read(Many("--head")), AcceptedIncreases(),
                    Threshold());
                var report = Markdown(comparison);
                if (One("--markdown") is { } markdown) Write(markdown, report);
                if (One("--output") is { } json) Write(json, ComparisonJson(comparison));
                Summarize(report);
                return comparison.Failed ? 1 : 0;
            }
            case "report":
            {
                var sources = JsonSerializer.Deserialize<string[]>(Required("--sources")) ?? [];
                if (sources.Any(source => source != LibrariesSource &&
                    !VerificationSuites.ProofSuites.Contains(source)))
                    throw new ArgumentException("Unrecognized proof cost source");
                var accepted = AcceptedIncreases();
                var mergeBase = VerificationRuns.Revision(Required("--merge-base"));
                string[] commits = [mergeBase];
                var measurer = MeasurerKey();
                Func<string, (string Path, string Digest)?> download;
                if (One("--repository") is { } repository)
                {
                    commits = ComparisonCommits(mergeBase, Directory.GetCurrentDirectory(),
                        Environment.GetEnvironmentVariable("GITHUB_BASE_REF"));
                    var runs = new VerificationRuns(repository, Required("--workflow"),
                        message => Console.WriteLine("::warning::" + message));
                    var directory = Required("--downloads");
                    download = commit => runs.ProofCostRows(commit, directory);
                }
                else download = _ => One("--published") is { } path ? (path, Required("--sha256")) : null;
                var bases = NearestRows(sources, commits, measurer, download);
                var headRows = Required("--head-rows");
                var reports = Report(sources, bases.ToDictionary(pair => pair.Key, pair => pair.Value.Rows),
                    headRows, accepted, Threshold());
                var output = Required("--output");
                var compared = reports.Where(report => report.Comparison is not null)
                    .Select(report => (report.Source, Comparison: report.Comparison!)).ToArray();
                // An entry is unused only when no compared source of this run matched it.
                var unused = compared.Select(report => report.Comparison.UnusedAccepted.AsEnumerable())
                    .Aggregate(accepted.AsEnumerable(), (left, right) => left.Intersect(right)).ToList();
                foreach (var (source, comparison) in reports)
                {
                    comparison?.UnusedAccepted.Clear();
                    var report = comparison is null
                        ? $"## Proof cost of {Cell(source)} (not compared)\n\n" +
                            $"No compatible rows found starting at merge base `{mergeBase}`. " +
                            $"Checked {commits.Length} commit(s).\n\n"
                        : Markdown(comparison, source, mergeBase, bases[source].Commit);
                    Write(Path.Combine(output, source + ".md"), report);
                    if (comparison is not null) Write(SourceFile(output, source), ComparisonJson(comparison));
                    Summarize(report);
                }
                if (compared.Length > 0) Summarize(string.Join('\n', UnusedLines(unused)) + "\n");
                var failed = compared.Where(report => report.Comparison.Failed).Select(report => report.Source)
                    .ToArray();
                if (failed.Length > 0)
                {
                    Console.WriteLine("Proof cost failed for: " + string.Join(", ", failed));
                    return 1;
                }
                var missing = sources.Where(source => !bases.ContainsKey(source)).ToArray();
                if (missing.Length > 0)
                {
                    // Without base rows Compare cannot flag a missing head measurement.
                    foreach (var source in missing)
                    {
                        var head = SourceFile(headRows, source);
                        if (File.Exists(head) && Read([head]).Rows.Count > 0) continue;
                        Console.WriteLine($"::error title=Proof cost of {source}::Nothing was measured at the head.");
                        return 1;
                    }
                    Console.WriteLine("::notice title=Proof cost not compared::No compatible baseline for " +
                        string.Join(", ", missing) + $". Compared {compared.Length} of {sources.Length} sources.");
                    if (One("--github-output") is { } path)
                        File.AppendAllText(path, $"uncompared={string.Join(',', missing)}\n");
                }
                else if (compared.Length > 0)
                    Console.WriteLine($"Proof cost passed: {compared.Length} sources compared.");
                return 0;
            }
            case "publish":
            {
                var output = Required("--output");
                Write(output, JsonSerializer.Serialize(Publish(Required("--rows"), MeasurerKey(),
                    Required("--commit")), Json) + "\n");
                Console.WriteLine(CertifiedLibraryDonor.ProofCostRows.DigestLine + Sha(output));
                return 0;
            }
            case "sources":
            {
                // Without a base every source is measured, as a manual run of the unchanged tree does.
                var changed = One("--base") is { Length: > 0 } before
                    ? Execute(["git", "diff", "--name-only", "--no-renames", before, "HEAD"], Required("--tree"))
                        is { Code: 0 } diff ? diff.Output.Split('\n', StringSplitOptions.TrimEntries)
                        : throw new InvalidOperationException("Could not list the paths changed since " + before)
                    : ["lakefile.toml"];
                var sources = JsonSerializer.Serialize(Sources(Required("--matrix"), changed));
                if (One("--output") is { } output) File.AppendAllText(output, $"sources={sources}\n");
                Console.WriteLine(sources);
                return 0;
            }
            default:
                throw new ArgumentException(Usage);
        }
    }
}
