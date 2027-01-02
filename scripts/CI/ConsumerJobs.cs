using System.Diagnostics;
using System.Globalization;
using System.Text;
using System.Text.Json;

/// <summary>Distribute the CLI's plans and require the exact files produced by their groups.</summary>
internal sealed class ConsumerJobs(string tool, string consumer, string plans, string revision)
{
    const int MatrixLimit = 256;
    internal sealed record Job(int catalog, string group);
    sealed record Catalog(string path, JsonElement plan);
    sealed record Schedule(string revision, Catalog[] catalogs, Job[] include);
    sealed record Problem(int? catalog, string? group, string message);
    sealed record Merge(bool passed, string[] problems, JsonElement results);
    sealed record GroupResult(string manifest, string revision, Row[] rows);
    sealed record Row(string id, string status, double elapsedSeconds);
    sealed record AuditResult(int count, string? error = null);
    static readonly JsonSerializerOptions RequiredFields = new()
    {
        AllowDuplicateProperties = false, RespectRequiredConstructorParameters = true, RespectNullableAnnotations = true
    };
    string SchedulePath => Path.Combine(plans, "schedule.json");

    string Input(string relative)
    {
        var path = Path.GetFullPath(relative, consumer);
        if (Path.IsPathRooted(relative) || !path.StartsWith(consumer + Path.DirectorySeparatorChar,
                StringComparison.Ordinal))
            throw new InvalidDataException("Expected a path inside the consumer checkout: " + relative);
        return path;
    }

    int Tool(string[] arguments, out string output)
    {
        ProcessStartInfo start = new("dotnet") { WorkingDirectory = consumer, RedirectStandardOutput = true };
        start.ArgumentList.Add(tool);
        foreach (var argument in arguments) start.ArgumentList.Add(argument);
        using var process = Process.Start(start) ?? throw new InvalidOperationException("Could not start leancil");
        output = process.StandardOutput.ReadToEnd();
        process.WaitForExit();
        return process.ExitCode;
    }

    static string[] Lines(string text) => text.Split('\n', StringSplitOptions.RemoveEmptyEntries |
        StringSplitOptions.TrimEntries);

    /// <summary>Each requested namespace must match a theorem in the audited library.</summary>
    internal static string[] AuditPrefixes(string project, string module, string prefixes)
    {
        if (project == "" && module == "" && prefixes == "") return [];
        if (string.IsNullOrWhiteSpace(project) || string.IsNullOrWhiteSpace(module))
            throw new InvalidDataException("Specify both audit-project and audit-module.");
        if (prefixes == "") return [module];
        var names = Lines(prefixes);
        return names.Length > 0 ? names : throw new InvalidDataException("Missing namespace in audit-prefixes.");
    }

    /// <summary>Only a complete pull request diff can narrow verification. No filter selects every row.</summary>
    internal string[] ChangedPaths(bool enabled, string eventName, string baseSha, string headSha)
    {
        if (!enabled || eventName != "pull_request") return [];
        static bool Commit(string sha) => sha.Length == 40 && sha.All(char.IsAsciiHexDigit);
        if (Commit(baseSha) && Commit(headSha))
        {
            try
            {
                var paths = Diff(baseSha, headSha);
                if (paths.Length > 0) return paths;
            }
            catch (Exception error) when (error is IOException or DecoderFallbackException or
                System.ComponentModel.Win32Exception) { }
        }
        Console.WriteLine("No usable pull request diff. Planning without a changed-file filter.");
        return [];
    }

    // Keep both sides of moves and preserve whitespace. The CLI receives each path as one argument.
    string[] Diff(string baseSha, string headSha)
    {
        ProcessStartInfo start = new("git")
        {
            WorkingDirectory = consumer,
            RedirectStandardOutput = true,
            ArgumentList = { "diff", "--name-only", "--no-renames", "-z", baseSha + "..." + headSha, "--" }
        };
        using var git = Process.Start(start) ?? throw new IOException("Could not start git.");
        // Leave room for the repeated --changed options. Never pass a truncated list to the planner.
        const int argumentBudget = 16 * 1024;
        var buffer = new byte[argumentBudget];
        var output = git.StandardOutput.BaseStream;
        int size = output.ReadAtLeast(buffer, buffer.Length, throwOnEndOfStream: false);
        if (size == buffer.Length) output.CopyTo(Stream.Null);
        git.WaitForExit();
        if (git.ExitCode != 0 || size == 0 || size == buffer.Length || buffer[size - 1] != 0) return [];
        var paths = new UTF8Encoding(false, true).GetString(buffer, 0, size - 1).Split('\0');
        return size + paths.Length * "--changed ./ ".Length <= argumentBudget ? paths : [];
    }

    /// <summary>Only catalog numbers and CLI group identifiers enter the Actions matrix.</summary>
    internal Job[] Plan(string manifest, string regressions, int maxParallel, string costs, string only, bool audit,
        int groups = 0, string[]? changed = null, string framework = "")
    {
        if (maxParallel is < 1 or > MatrixLimit)
            throw new InvalidDataException("max-parallel must be an integer between 1 and 256.");
        if (groups == 0) groups = maxParallel;
        if (groups is < 1 or > MatrixLimit)
            throw new InvalidDataException("groups must be an integer between 0 and 256.");
        Directory.CreateDirectory(plans);
        List<Catalog> catalogs = [];
        List<Job> jobs = [];
        var changes = (changed ?? []).SelectMany(path => new[] { "--changed", "./" + path }).ToArray();
        string[] paths = [manifest, .. Lines(regressions)];
        if (paths.Select(Input).Distinct(StringComparer.Ordinal).Count() != paths.Length)
            throw new InvalidDataException("Duplicate consumer manifest.");
        foreach (var path in paths)
        {
            var number = catalogs.Count + 1;
            string[] filters = number == 1 ? [.. Lines(only).SelectMany(value => new[] { "--only", value })] : [];
            if (number == 1 && framework.Length > 0) filters = [.. filters, "--framework", framework.Trim()];
            var cost = costs.Length > 0 ? Path.Combine(Input(costs), number + ".json") : null;
            if (Tool(["gates", Input(path), "--plan", groups.ToString(CultureInfo.InvariantCulture), "--format",
                    "json", .. filters, .. changes, .. cost is null ? Array.Empty<string>() : ["--costs", cost]],
                    out var output) != 0)
                throw new InvalidOperationException("Planning failed for " + path + "\n" + output);
            var plan = JsonSerializer.Deserialize<JsonElement>(output);
            bool empty = plan.GetProperty("selected").GetArrayLength() == 0;
            if (plan.GetProperty("revision").GetString() != revision || (empty && changes.Length == 0) ||
                empty != (plan.GetProperty("groups").GetArrayLength() == 0))
                throw new InvalidDataException("Invalid selection or wrong consumer revision: " + path);
            catalogs.Add(new(path, plan));
            int index = 0;
            foreach (var group in plan.GetProperty("groups").EnumerateArray())
            {
                string id = "job-" + ++index;
                if (group.GetProperty("id").GetString() != id || index > groups)
                    throw new InvalidDataException("Unexpected group in " + path);
                jobs.Add(new(number, id));
            }
        }
        if (audit && jobs.Count > 0) jobs.Add(new(0, "audit"));
        if (jobs.Count > MatrixLimit) throw new InvalidDataException("Expected at most 256 jobs.");
        File.WriteAllText(SchedulePath, JsonSerializer.Serialize(new Schedule(revision, [.. catalogs], [.. jobs])));
        return [.. jobs];
    }

    Schedule Read()
    {
        var schedule = JsonSerializer.Deserialize<Schedule>(File.ReadAllText(SchedulePath));
        return schedule is not null && schedule.revision == revision ? schedule
            : throw new InvalidDataException("Missing plan or wrong consumer revision.");
    }

    string WritePlan(int number, Catalog catalog)
    {
        var path = Path.Combine(plans, number + ".json");
        File.WriteAllText(path, catalog.plan.GetRawText());
        return path;
    }

    /// <summary>Run exactly the assigned group, or the separately requested support audit.</summary>
    internal int Run(Job job, string directory, string auditProject, string auditModule,
        string auditPrefixes, bool fresh)
    {
        var schedule = Read();
        if (!schedule.include.Contains(job)) throw new InvalidDataException("Unplanned job " + job);
        Directory.CreateDirectory(directory);
        var results = Path.Combine(directory, "results.json");
        if (job.group == "audit")
        {
            var prefixes = AuditPrefixes(auditProject, auditModule, auditPrefixes);
            return Invoke(["audit-library", "--project", Input(auditProject), "--module", auditModule,
                .. prefixes.SelectMany(name => new[] { "--prefix", name }), "--results", results]);
        }
        var catalog = schedule.catalogs[job.catalog - 1];
        return Invoke(["gates", Input(catalog.path), "--plan-group", WritePlan(job.catalog, catalog), job.group,
            "--results", results, .. fresh ? new[] { "--fresh" } : []]);
    }

    int Invoke(string[] arguments)
    {
        int exit = Tool(arguments, out var output);
        Console.Write(output);
        return exit;
    }

    // Row ids and statuses can contain consumer text. Keep the job summary plain and single-line.
    static string Cell(string text) => System.Net.WebUtility.HtmlEncode(text.ReplaceLineEndings(" "))
        .Replace("|", "&#124;", StringComparison.Ordinal);

    static string? ReadResult<T>(string path, Func<T, byte[], string?> inspect) where T : class
    {
        if (!File.Exists(path)) return "Missing results.";
        try
        {
            var bytes = File.ReadAllBytes(path);
            var result = JsonSerializer.Deserialize<T>(bytes, RequiredFields);
            if (result is not null) return inspect(result, bytes);
        }
        catch (JsonException) { }
        catch (Exception error) when (error is IOException or UnauthorizedAccessException)
        {
            return "Could not read or copy results.";
        }
        return "Malformed results.";
    }

    // A result outside its assigned group cannot discharge another worker's assumptions.
    static string? CopyGroup(string path, string directory, JsonElement plan, JsonElement group) =>
        ReadResult<GroupResult>(path, (result, bytes) =>
        {
            if (result.manifest != plan.GetProperty("manifest").GetString()) return "Wrong manifest.";
            if (result.revision != plan.GetProperty("revision").GetString()) return "Wrong revision.";
            if (result.rows.Any(row => row is null || string.IsNullOrWhiteSpace(row.status) ||
                    !double.IsFinite(row.elapsedSeconds) || row.elapsedSeconds < 0))
                return "Malformed row.";
            var ids = result.rows.Select(row => row.id).ToArray();
            if (ids.Distinct(StringComparer.Ordinal).Count() != ids.Length) return "Duplicate row.";
            if (!ids.SequenceEqual(group.GetProperty("rows").EnumerateArray().Select(id => id.GetString())))
                return "Rows do not match the assigned group.";
            Directory.CreateDirectory(directory);
            var pending = Path.Combine(directory, "results.tmp");
            File.WriteAllBytes(pending, bytes);
            File.Move(pending, Path.Combine(directory, "results.json"));
            return null;
        });

    Merge Collect(int number, Catalog catalog, Func<int, string, string> fileFor, List<Problem> problems)
    {
        var plan = catalog.plan;
        var directory = Directory.CreateDirectory(Path.Combine(plans, $"results-{number}-{Guid.NewGuid():N}"));
        foreach (var group in plan.GetProperty("groups").EnumerateArray())
        {
            var id = group.GetProperty("id").GetString()!;
            var error = CopyGroup(fileFor(number, id), Path.Combine(directory.FullName, id), plan, group);
            if (error is not null) problems.Add(new(number, id, error));
        }

        var planPath = WritePlan(number, catalog);
        Merge? Check(string path)
        {
            var exit = Tool(["gates", Input(catalog.path), "--require-results", path, "--plan",
                planPath, "--format", "json"], out var output);
            try
            {
                var report = JsonSerializer.Deserialize<Merge>(output, RequiredFields);
                return exit != 0 && report is not null ? report with { passed = false } : report;
            }
            catch (JsonException) { return null; }
        }

        if (Check(directory.FullName) is { } merged) return merged;
        // A malformed nested field can prevent the CLI from producing any report. Ask it to isolate
        // unreadable groups, then compose the survivors together. A failed verdict still has a report.
        var groups = directory.GetDirectories();
        if (groups.Length > 0 && Check(directory.CreateSubdirectory("empty").FullName) is not null)
        {
            bool removed = false;
            foreach (var group in groups.OrderBy(group => group.Name, StringComparer.Ordinal))
            {
                if (Check(group.FullName) is not null) continue;
                problems.Add(new(number, group.Name, "The CLI could not read the group results."));
                File.Delete(Path.Combine(group.FullName, "results.json"));
                removed = true;
            }
            if (removed && Check(directory.FullName) is { } recovered) return recovered;
        }
        problems.Add(new(number, null, "The CLI could not produce a merge report."));
        return new(false, [], JsonSerializer.SerializeToElement(new
        {
            manifest = plan.GetProperty("manifest"), revision, rows = Array.Empty<object>()
        }));
    }

    /// <summary>Summarize all available rows, including failures. The CLI decides whether each plan passed.</summary>
    internal int Require(string downloads, string prefix, string output, string summary, string matrixResult)
    {
        var schedule = Read();
        bool empty = schedule.include.Length == 0;
        List<Problem> problems = [];
        string expectedMatrix = empty ? "skipped" : "success";
        if (matrixResult != expectedMatrix)
            problems.Add(new(null, null, $"Expected matrix result '{expectedMatrix}', got '{matrixResult}'."));
        if (schedule.catalogs.Length == 0) problems.Add(new(null, null, "No catalogs were planned."));
        var costs = Directory.CreateDirectory(Path.Combine(output, "costs")).FullName;
        List<object> reports = [];
        StringBuilder table = new("## LeanCIL verification\n\n");
        if (empty) table.AppendLine("No rows were selected by the changed files.");
        else table.AppendLine("| Catalog | Row | Status | Seconds |\n|---|---|---|---:|");
        // download-artifact unpacks a single matching artifact directly under the requested path.
        string FileFor(int number, string group)
        {
            var directory = schedule.include.Length == 1 ? downloads :
                Path.Combine(downloads, $"{prefix}{number}-{group}");
            return Path.Combine(directory, "results.json");
        }

        var expected = schedule.include.Select(job => FileFor(job.catalog, job.group)).ToHashSet();
        if (Directory.Exists(downloads) && Directory.EnumerateFiles(downloads, "*", SearchOption.AllDirectories)
                .Any(path => !expected.Contains(path)))
            problems.Add(new(null, null, "Unexpected file in the downloaded shard results."));
        bool catalogsPassed = true;
        for (var index = 0; index < schedule.catalogs.Length; index++)
        {
            int number = index + 1;
            var catalog = schedule.catalogs[index];
            var plan = catalog.plan;
            var report = Collect(number, catalog, FileFor, problems);
            catalogsPassed &= report.passed;
            foreach (var problem in report.problems) Console.Error.WriteLine(problem.ReplaceLineEndings(" "));
            var merged = report.results;
            var selected = plan.GetProperty("selected").EnumerateArray().Select(id => id.GetString()!).ToArray();
            if (empty && (selected.Length != 0 ||
                    plan.GetProperty("selection").GetProperty("changed").GetArrayLength() == 0))
                problems.Add(new(number, null, "An empty matrix requires an empty changed-file selection."));
            var rows = merged.GetProperty("rows").EnumerateArray()
                .ToDictionary(row => row.GetProperty("id").GetString()!, StringComparer.Ordinal);
            foreach (string id in selected)
            {
                bool found = rows.TryGetValue(id, out var row);
                string status = found ? row.GetProperty("status").GetString()! : "MISSING";
                string seconds = found ? row.GetProperty("elapsedSeconds").GetRawText() : "n/a";
                table.AppendLine($"| {number} | {Cell(id)} | {Cell(status)} | {Cell(seconds)} |");
            }
            File.WriteAllText(Path.Combine(costs, number + ".json"), JsonSerializer.Serialize(merged));
            reports.Add(new { catalog.path, selected, report.problems, results = merged,
                missing = selected.Except(rows.Keys),
                coverage = rows.Values.GroupBy(row => row.GetProperty("status").GetString()!)
                    .ToDictionary(group => group.Key, group => group.Count()) });
        }
        if (schedule.include.Contains(new(0, "audit")))
        {
            var error = ReadResult<AuditResult>(FileFor(0, "audit"), (audit, bytes) =>
            {
                File.WriteAllBytes(Path.Combine(output, "audit.json"), bytes);
                if (audit.error is not null)
                    return string.IsNullOrWhiteSpace(audit.error) ? "Audit failed." : audit.error;
                return audit.count > 0 ? null : "No theorems were audited.";
            });
            if (error is not null) problems.Add(new(0, "audit", error));
        }
        foreach (var problem in problems)
        {
            var scope = problem.catalog is null ? "Workflow" : $"Catalog {problem.catalog}";
            if (problem.group is not null) scope += $", group {problem.group}";
            Console.Error.WriteLine($"{scope}: {problem.message.ReplaceLineEndings(" ")}");
        }
        bool passed = catalogsPassed && problems.Count == 0;
        File.AppendAllText(summary, table.ToString());
        File.WriteAllText(Path.Combine(output, "results.json"),
            JsonSerializer.Serialize(new { revision, matrixResult, passed, problems, catalogs = reports }));
        return passed ? 0 : 1;
    }
}
