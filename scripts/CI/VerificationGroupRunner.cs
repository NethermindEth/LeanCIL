using System.Diagnostics;
using System.Text.Json;
using System.Text.RegularExpressions;

/// <summary>Runs independent suites sequentially, retaining every failure and each suite's own cache.</summary>
internal static partial class VerificationGroupRunner
{
    [GeneratedRegex(@"\A[a-z]+(?:-[a-z]+)*\z")]
    private static partial Regex SuiteName { get; }

    internal static async Task<int> Run(string[] command, string[] suites, string artifacts)
    {
        var invalidSuites = suites.Length == 0 ||
            suites.Distinct(StringComparer.Ordinal).Count() != suites.Length ||
            suites.Any(suite => !SuiteName.IsMatch(suite));
        if (command.Length == 0 || invalidSuites)
            throw new ArgumentException("Expected a command and distinct suite names");
        artifacts = Path.GetFullPath(artifacts);
        Directory.CreateDirectory(artifacts);
        var failed = false;
        var runs = new List<SuiteRun>();
        var summary = Environment.GetEnvironmentVariable("GITHUB_STEP_SUMMARY");
        long? summaryLength = null;
        foreach (var suite in suites)
        {
            var started = DateTime.UtcNow;
            var clock = Stopwatch.StartNew();
            int? exitCode = null;
            var start = new ProcessStartInfo(command[0])
            {
                UseShellExecute = false, CreateNoWindow = true,
                RedirectStandardOutput = true, RedirectStandardError = true
            };
            foreach (var argument in command.Skip(1).Concat(["--suite", suite])) start.ArgumentList.Add(argument);
            start.Environment["LEANCIL_SUITE"] = suite;
            start.Environment["LEANCIL_CACHE_DIR"] = Path.Combine(artifacts, "suite-caches", suite);
            using var log = new StreamWriter(Path.Combine(artifacts, "verification-" + suite + ".log"));
            var outputLock = new object();
            async Task Copy(StreamReader reader)
            {
                while (await reader.ReadLineAsync() is { } line)
                    lock (outputLock)
                    {
                        Console.WriteLine(line);
                        log.WriteLine(line);
                    }
            }
            // Each member's output folds under its own name in the job log.
            Console.WriteLine("::group::Running suite " + suite);
            try
            {
                using var process = Process.Start(start) ??
                    throw new InvalidOperationException("Could not start suite");
                await Task.WhenAll(Copy(process.StandardOutput), Copy(process.StandardError),
                    process.WaitForExitAsync());
                log.WriteLine("Suite exit code: " + process.ExitCode);
                exitCode = process.ExitCode;
                failed |= process.ExitCode != 0;
            }
            catch (System.ComponentModel.Win32Exception error)
            {
                log.WriteLine(error);
                Console.Error.WriteLine(error.Message);
                failed = true;
            }
            log.Flush();
            var seconds = clock.Elapsed.TotalSeconds;
            Console.WriteLine("::endgroup::");
            // Identify the failed suite in multi-suite jobs; a single-suite job has its suite name.
            if (exitCode != 0)
                Console.WriteLine($"::error title=Suite {suite} failed::{suite} " +
                    (exitCode is { } code ? $"exited with code {code}" : "could not start") +
                    $"; its output is under \"Running suite {suite}\" and in verification-{suite}.log.");
            var run = new SuiteRun(suite, started, exitCode, seconds);
            runs.Add(run);
            SaveRuns(artifacts, runs);
            if (summary is { Length: > 0 }) summaryLength = AppendSummary(summary, summaryLength, run);
        }
        return failed ? 1 : 0;
    }

    static long AppendSummary(string path, long? previousLength, SuiteRun run)
    {
        using var output = new StreamWriter(path, append: true);
        // A child such as SelfAdmission may have appended its own report after the previous suite.
        if (output.BaseStream.Length != previousLength)
        {
            if (output.BaseStream.Length > 0) output.WriteLine();
            output.WriteLine("| Suite | Result | Seconds |");
            output.WriteLine("| --- | --- | ---: |");
        }
        var result = run.ExitCode == 0 ? run.Result : $"**{run.Result}**";
        output.WriteLine(FormattableString.Invariant($"| {run.Suite} | {result} | {run.DurationSeconds:F1} |"));
        output.Flush();
        return output.BaseStream.Length;
    }

    // An interruption during publication must leave the previous complete results readable.
    static void SaveRuns(string artifacts, List<SuiteRun> runs)
    {
        var path = Path.Combine(artifacts, SuiteRunsFile);
        var pending = path + ".tmp";
        try
        {
            File.WriteAllText(pending, JsonSerializer.Serialize(runs, Json));
            File.Move(pending, path, overwrite: true);
        }
        finally { File.Delete(pending); }
    }

    /// <summary>A failed start has no exit code. Older runs may have no wall time.</summary>
    internal sealed record SuiteRun(string Suite, DateTime StartedAtUtc, int? ExitCode, double? DurationSeconds = null)
    {
        internal string Result => ExitCode switch { 0 => "passed", null => "could not start", _ => "failed" };
    }

    /// <summary>The members a group ran, in order. What was written from one start to the next is that member's.</summary>
    internal const string SuiteRunsFile = "verification-suites.json";

    internal static readonly JsonSerializerOptions Json = new() { PropertyNamingPolicy = JsonNamingPolicy.CamelCase };
}
