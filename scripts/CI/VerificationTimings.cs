#:include VerificationGroupRunner.cs

using System.Globalization;
using System.Text.Json;
using System.Text.Json.Nodes;

internal static class VerificationTimings
{
    internal static readonly JsonSerializerOptions Json = new() { WriteIndented = true, PropertyNamingPolicy = JsonNamingPolicy.CamelCase };

    internal sealed record Stage(string Suite, string StageName, int Count, double DurationSeconds, double MaxSeconds, int Failures);

    internal sealed record SuiteGroup(string Artifact, string RunsFile, VerificationGroupRunner.SuiteRun[] Runs);

    internal sealed record Fixture(string Suite, string Script, string Decision, double LookupSeconds,
        double? BuildSeconds, string TraceFile, int TraceLine);

    internal sealed record FixtureCounts(string Artifact, string Suite, int Shared, int Source, int Inline, int Failed,
        double LookupSeconds, int TimedBuilds, double? BuildSeconds);

    /// <summary>Nested traces belong to the artifact holding their verification-traces directory.</summary>
    static string Artifact(string relative)
    {
        var parts = relative.Split('/');
        var traces = Array.IndexOf(parts, "verification-traces");
        var count = traces >= 0 ? traces : parts.Length - 1;
        return count == 0 ? "." : string.Join('/', parts[..count]);
    }

    /// <summary>A job supplies its own file. The combined report keeps each downloaded attempt separate.</summary>
    static IEnumerable<SuiteGroup> SuiteGroups(string root, string? runs)
    {
        IEnumerable<string> files = runs is not null ? [runs] : !Directory.Exists(root) ? [] :
            Directory.EnumerateFiles(root, VerificationGroupRunner.SuiteRunsFile, SearchOption.AllDirectories)
                .Order(StringComparer.Ordinal);
        foreach (var path in files)
        {
            // A job can fail before its first member finishes.
            if (!File.Exists(path)) continue;
            var file = runs is null ? Path.GetRelativePath(root, path).Replace('\\', '/') : Path.GetFileName(path);
            yield return new(Artifact(file), file, ReadSuites(path));
        }
    }

    static VerificationGroupRunner.SuiteRun[] ReadSuites(string path)
    {
        try
        {
            var members = JsonSerializer.Deserialize<VerificationGroupRunner.SuiteRun[]>(File.ReadAllText(path), Json);
            if (members is null || members.Any(run => run is null || string.IsNullOrWhiteSpace(run.Suite) ||
                    run.StartedAtUtc == default ||
                    run.DurationSeconds is { } seconds && (!double.IsFinite(seconds) || seconds < 0)))
                throw new FormatException($"{path}: invalid suite timings");
            return members;
        }
        catch (JsonException error)
        {
            throw new FormatException($"{path}: invalid suite timings: {error.Message}", error);
        }
    }

    /// <summary>Attribute each source build to the most recent decision for its script in that trace.</summary>
    internal static List<Fixture> Fixtures(IEnumerable<JsonObject> records)
    {
        var fixtures = new List<Fixture>();
        var latest = new Dictionary<(string File, string Suite, string Script), int>();
        // Collect preserves trace line order. A retry adds time only until the next preparation decision.
        foreach (var record in records)
        {
            var stage = record["stage"]!.GetValue<string>();
            var command = record["command"]!.AsArray();
            var selection = stage == "Selecting fixture build";
            if (!selection && !IsFixtureBuild(stage, command)) continue;
            var file = record["traceFile"]!.GetValue<string>();
            var line = record["traceLine"]!.GetValue<int>();
            var suite = record["suite"]!.GetValue<string>();
            var seconds = record["durationSeconds"]!.GetValue<double>();
            if (selection)
            {
                if (command.Count != 2 ||
                    command[0]!.GetValue<string>() is not ("shared" or "source" or "inline" or "failed"))
                    throw new FormatException($"{file}:{line}: invalid fixture decision");
                var script = command[1]!.GetValue<string>();
                latest[(file, suite, script)] = fixtures.Count;
                fixtures.Add(new(suite, script, command[0]!.GetValue<string>(), seconds, null, file, line));
            }
            else if (latest.TryGetValue((file, suite, command[2]!.GetValue<string>()), out var index) &&
                     fixtures[index] is { Decision: "source" } fixture)
                fixtures[index] = fixture with { BuildSeconds = (fixture.BuildSeconds ?? 0) + seconds };
        }
        return fixtures;
    }

    static bool IsFixtureBuild(string stage, JsonArray command) =>
        command.Count >= 3 && command[0]!.GetValue<string>() == "dotnet" &&
        command[1]!.GetValue<string>() == "build" && stage == "Building " + command[2]!.GetValue<string>();

    static FixtureCounts CountFixtures(IGrouping<(string Artifact, string Suite), Fixture> group)
    {
        int Count(string decision) => group.Count(fixture => fixture.Decision == decision);
        var builds = group.Where(fixture => fixture.BuildSeconds.HasValue).ToArray();
        return new(group.Key.Artifact, group.Key.Suite, Count("shared"), Count("source"), Count("inline"),
            Count("failed"), group.Sum(fixture => fixture.LookupSeconds), builds.Length,
            builds.Length > 0 ? builds.Sum(fixture => fixture.BuildSeconds) : null);
    }

    internal static List<JsonObject> Collect(string root)
    {
        var records = new List<JsonObject>();
        if (!Directory.Exists(root)) return records;
        foreach (var path in Directory.EnumerateFiles(root, "*.jsonl", SearchOption.AllDirectories).Order(StringComparer.Ordinal))
        {
            var lineNumber = 0;
            foreach (var line in File.ReadLines(path))
            {
                lineNumber++;
                if (string.IsNullOrWhiteSpace(line)) continue;
                try
                {
                    var record = JsonNode.Parse(line) as JsonObject ?? throw new FormatException("Expected an object");
                    var duration = record["durationSeconds"]?.GetValue<double>() ?? throw new FormatException("Missing duration");
                    var exit = record["exitCode"]?.ToJsonString() ?? "";
                    if (!double.IsFinite(duration) || duration < 0 || exit.Length == 0 ||
                        !exit.TrimStart('-').All(char.IsAsciiDigit) || exit == "-" ||
                        record["stage"] is not JsonValue stage || !stage.TryGetValue<string>(out _) ||
                        record["transcript"] is not JsonValue transcript || !transcript.TryGetValue<string>(out _) ||
                        record["suite"] is not null && (record["suite"] is not JsonValue suite || !suite.TryGetValue<string>(out _)) ||
                        record["command"] is not JsonArray command || command.Any(part => part is not JsonValue value || !value.TryGetValue<string>(out _)))
                        throw new FormatException("Invalid stage record");
                    record["suite"] = record["suite"]?.GetValue<string>() is { Length: > 0 } name ? name : "local";
                    record["traceFile"] = Path.GetRelativePath(root, path).Replace('\\', '/');
                    record["traceLine"] = lineNumber;
                    records.Add(record);
                }
                catch (Exception error) when (error is JsonException or InvalidOperationException or FormatException)
                {
                    throw new FormatException($"{path}:{lineNumber}: invalid timing record: {error.Message}", error);
                }
            }
        }
        return records;
    }

    internal static List<Stage> Summarize(IEnumerable<JsonObject> records) => records
        .GroupBy(record => (Suite: record["suite"]!.GetValue<string>(), Name: record["stage"]!.GetValue<string>()))
        .Select(group => new Stage(group.Key.Suite, group.Key.Name, group.Count(),
            group.Sum(record => record["durationSeconds"]!.GetValue<double>()),
            group.Max(record => record["durationSeconds"]!.GetValue<double>()),
            group.Count(record => record["exitCode"]!.ToJsonString() is not ("0" or "-0"))))
        .OrderByDescending(group => group.DurationSeconds).ThenBy(group => group.Suite, StringComparer.Ordinal)
        .ThenBy(group => group.StageName, StringComparer.Ordinal).ToList();

    internal static string Markdown(IReadOnlyList<Stage> groups, int count,
        SuiteGroup[]? suiteGroups = null, FixtureCounts[]? fixtureCounts = null)
    {
        static string Cell(string value) => value.Replace("&", "&amp;").Replace("<", "&lt;").Replace(">", "&gt;")
            .Replace("\"", "&quot;").Replace("'", "&#x27;").Replace("|", "\\|").Replace('\n', ' ').Replace('\r', ' ');
        var lines = new List<string>
        {
            "## Verification stage timings", "",
            $"{count} completed stages. Durations are inclusive: parent suite commands overlap child stages, so these totals must not be added to estimate wall time.", "",
            "Full command transcripts and all timing records are retained in the verification artifacts. Combined reports include retained rerun attempts; each record identifies its source artifact."
        };
        if (suiteGroups?.Any(group => group.Runs.Length > 0) == true)
        {
            lines.AddRange(["", "| Artifact | Suite | Result | Wall seconds |", "| --- | --- | --- | ---: |"]);
            foreach (var group in suiteGroups)
            foreach (var run in group.Runs)
            {
                var duration = run.DurationSeconds?.ToString("F1", CultureInfo.InvariantCulture) ?? "unavailable";
                lines.Add($"| {Cell(group.Artifact)} | {Cell(run.Suite)} | {run.Result} | {duration} |");
            }
        }
        if (fixtureCounts is { Length: > 0 })
        {
            lines.AddRange(["", "Fixture preparation includes only recorded scheduling decisions. " +
                "Source builds can run in parallel. Inline builds run inside the fixture command and have no " +
                "separate build time. Suite wall times already include preparation.", "",
                "| Artifact | Suite | Shared | Source | Inline | Failed lookups | Lookup seconds | Timed builds | " +
                "Build seconds |", "| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |"]);
            foreach (var row in fixtureCounts)
            {
                var lookup = row.LookupSeconds.ToString("F3", CultureInfo.InvariantCulture);
                var build = row.BuildSeconds?.ToString("F3", CultureInfo.InvariantCulture) ?? "—";
                lines.Add($"| {Cell(row.Artifact)} | {Cell(row.Suite)} | {row.Shared} | {row.Source} | " +
                    $"{row.Inline} | {row.Failed} | {lookup} | {row.TimedBuilds} | {build} |");
            }
        }
        if (groups.Count > 0)
        {
            lines.AddRange(["", "Longest accumulated stages (up to 20):", "",
                "| Suite | Stage | Calls | Inclusive seconds | Longest call | Nonzero exits |",
                "| --- | --- | ---: | ---: | ---: | ---: |"]);
            foreach (var group in groups.Take(20))
                lines.Add(string.Create(CultureInfo.InvariantCulture, $"| {Cell(group.Suite)} | {Cell(group.StageName)} | {group.Count} | {group.DurationSeconds:F1} | {group.MaxSeconds:F1} | {group.Failures} |"));
            lines.AddRange(["", "Nonzero exits include intentionally rejected negative tests; the suite job result determines success."]);
        }
        else lines.AddRange(["", "No completed stage timings were available; inspect the job log and any partial transcripts."]);
        return string.Join('\n', lines) + "\n";
    }

    internal static void Run(string[] args)
    {
        const string usage = "Usage: --root <directory> --output <json> --markdown <markdown> " +
            "[--runs <verification-suites.json>] [--github-summary]";
        if (args.Contains("--help") || args.Contains("-h"))
        {
            Console.WriteLine("Summarize completed verification stages while retaining every original record.\n" + usage);
            return;
        }
        args = args.SelectMany(argument => argument.StartsWith("--", StringComparison.Ordinal) && argument.Contains('=')
            ? argument.Split('=', 2) : [argument]).ToArray();
        string? root = null, output = null, markdown = null, runs = null;
        var githubSummary = false;
        for (var index = 0; index < args.Length; index++)
        {
            switch (args[index])
            {
                case "--root" when index + 1 < args.Length: root = args[++index]; break;
                case "--runs" when index + 1 < args.Length: runs = args[++index]; break;
                case "--output" when index + 1 < args.Length: output = args[++index]; break;
                case "--markdown" when index + 1 < args.Length: markdown = args[++index]; break;
                case "--github-summary": githubSummary = true; break;
                default: throw new ArgumentException(usage);
            }
        }
        if (root is null || output is null || markdown is null) throw new ArgumentException("--root, --output and --markdown are required");
        var records = Collect(root);
        var groups = Summarize(records);
        var suiteGroups = SuiteGroups(root, runs).ToArray();
        var fixtures = Fixtures(records);
        var fixtureCounts = fixtures
            .GroupBy(fixture => (Artifact: runs is null ? Artifact(fixture.TraceFile) : ".", fixture.Suite))
            .OrderBy(group => group.Key.Artifact, StringComparer.Ordinal)
            .ThenBy(group => group.Key.Suite, StringComparer.Ordinal).Select(CountFixtures).ToArray();
        var report = Markdown(groups, records.Count, suiteGroups, fixtureCounts);
        foreach (var path in new[] { output, markdown }) Directory.CreateDirectory(Path.GetDirectoryName(Path.GetFullPath(path))!);
        File.WriteAllText(output, JsonSerializer.Serialize(new
        {
            durationSemantics = "inclusive, possibly overlapping",
            suiteGroups, fixtures, fixtureCounts,
            stages = groups.Select(group => new { group.Suite, stage = group.StageName, group.Count, group.DurationSeconds, group.MaxSeconds, group.Failures }),
            records
        }, Json) + "\n");
        File.WriteAllText(markdown, report);
        if (githubSummary && Environment.GetEnvironmentVariable("GITHUB_STEP_SUMMARY") is { Length: > 0 } summary)
        {
            // The group runner already appended this job's suite outcomes as each member finished.
            var step = runs is null ? report : Markdown(groups, records.Count, fixtureCounts: fixtureCounts);
            File.AppendAllText(summary, step);
        }
        Console.WriteLine($"Recorded {records.Count} completed stages in {output}");
    }
}
