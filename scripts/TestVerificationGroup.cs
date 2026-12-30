#!/usr/bin/env dotnet
#:property PublishAot=false
#:include Verification/FixtureFailures.cs
#:include CI/VerificationGroupRunner.cs

using System.Reflection;

if (args is ["--suite", var suite])
{
    Console.WriteLine(suite + ":" + Environment.GetEnvironmentVariable("LEANCIL_SUITE"));
    var cache = Environment.GetEnvironmentVariable("LEANCIL_CACHE_DIR")!;
    Directory.CreateDirectory(cache);
    if (File.Exists(Path.Combine(cache, "visited"))) return 4;
    File.WriteAllText(Path.Combine(cache, "visited"), suite);
    Console.Error.WriteLine("stderr " + suite);
    if (suite == "reports")
        File.AppendAllText(Environment.GetEnvironmentVariable("GITHUB_STEP_SUMMARY")!, "\n## Child report\n");
    if (suite == "throws")
    {
        Console.SetError(TextWriter.Null);
        await Task.Yield();
        throw new InvalidOperationException("deliberate fixture failure");
    }
    return suite == "fails" ? 3 : 0;
}
var directory = Path.GetFullPath(Path.Combine("artifacts", "group-test-" + Guid.NewGuid().ToString("N")));
string[] command = ["dotnet", Assembly.GetExecutingAssembly().Location];
var summary = Path.Combine(Path.GetTempPath(), "group-summary-" + Guid.NewGuid().ToString("N") + ".md");
Environment.SetEnvironmentVariable("GITHUB_STEP_SUMMARY", summary);
var console = Console.Out;
var printed = new StringWriter();
Console.SetOut(printed);
var result = await VerificationGroupRunner.Run(command, ["fails", "passes", "outlines-control"], directory);
Console.SetOut(console);
Environment.SetEnvironmentVariable("GITHUB_STEP_SUMMARY", null);
if (result != 1) throw new InvalidOperationException("A failed member must fail the group");
// A multi-suite job must identify the failed suite in its annotation and summary.
var annotations = printed.ToString().Split('\n').Where(line => line.StartsWith("::error", StringComparison.Ordinal))
    .ToArray();
var rows = File.ReadAllLines(summary);
File.Delete(summary);
if (annotations is not [var annotation] ||
    !annotation.StartsWith("::error title=Suite fails failed::fails exited with code 3", StringComparison.Ordinal) ||
    !printed.ToString().Contains("::group::Running suite passes", StringComparison.Ordinal) ||
    rows.Length != 5 || !rows[2].StartsWith("| fails | **failed** |", StringComparison.Ordinal) ||
    !rows[3].StartsWith("| passes | passed |", StringComparison.Ordinal) ||
    !rows[4].StartsWith("| outlines-control | passed |", StringComparison.Ordinal))
    throw new InvalidOperationException("Each member's result must be reported on its own");
foreach (var name in new[] { "fails", "passes", "outlines-control" })
{
    var log = File.ReadAllText(Path.Combine(directory, "verification-" + name + ".log"));
    if (!log.Contains(name + ":" + name, StringComparison.Ordinal) ||
        !log.Contains("stderr " + name, StringComparison.Ordinal) ||
        File.ReadAllText(Path.Combine(directory, "suite-caches", name, "visited")) != name)
        throw new InvalidOperationException("Every member must run with its own log and cache");
}
// Proof cost attributes an output to the member running when it was written, so order and starts matter.
var runs = System.Text.Json.JsonSerializer.Deserialize<VerificationGroupRunner.SuiteRun[]>(
    File.ReadAllText(Path.Combine(directory, VerificationGroupRunner.SuiteRunsFile)), VerificationGroupRunner.Json)!;
foreach (var (index, run) in runs.Index())
{
    var reported = FormattableString.Invariant($"| {run.DurationSeconds:F1} |");
    if (run.DurationSeconds is not > 0 || !rows[index + 2].EndsWith(reported, StringComparison.Ordinal))
        throw new InvalidOperationException("Passed and failed suites must retain their reported wall times");
}
if (!runs.Select(run => (run.Suite, run.ExitCode)).SequenceEqual(
        [("fails", 3), ("passes", 0), ("outlines-control", 0)]) ||
    !runs.Zip(runs.Skip(1)).All(pair => pair.First.StartedAtUtc < pair.Second.StartedAtUtc) ||
    File.GetLastWriteTimeUtc(Path.Combine(directory, "suite-caches", "passes", "visited")) is var written &&
        (written < runs[1].StartedAtUtc || written >= runs[2].StartedAtUtc))
    throw new InvalidOperationException("Each member's start must bracket what it wrote");
Environment.SetEnvironmentVariable("GITHUB_STEP_SUMMARY", summary);
if (await VerificationGroupRunner.Run(command, ["other", "reports"], directory) != 0)
    throw new InvalidOperationException("A passing group must pass");
Environment.SetEnvironmentVariable("GITHUB_STEP_SUMMARY", null);
var interleaved = File.ReadAllLines(summary);
File.Delete(summary);
if (!interleaved.Contains("## Child report") || interleaved[^3] != "| Suite | Result | Seconds |" ||
    !interleaved[^1].StartsWith("| reports | passed |", StringComparison.Ordinal))
    throw new InvalidOperationException("A child report must not take the next suite's result row");
Console.SetOut(printed);
var throwing = await VerificationGroupRunner.Run(command, ["throws"], directory);
Console.SetOut(console);
var failure = File.ReadAllText(Path.Combine(directory, "verification-throws.log")).ReplaceLineEndings("\n");
if (throwing != 1 || !failure.Contains("Suite exit code: 1\n", StringComparison.Ordinal) ||
    !failure.Contains("System.InvalidOperationException: deliberate fixture failure", StringComparison.Ordinal) ||
    failure.Contains("Unhandled exception", StringComparison.Ordinal))
    throw new InvalidOperationException("A throwing fixture must print the error and exit with code 1.\n" + failure);
foreach (string[] invalid in new[] { Array.Empty<string>(), new[] { "passes", "passes" }, new[] { "../escape" },
    new[] { "-control" }, new[] { "control-" }, new[] { "control--objects" }, new[] { "control\n" } })
{
    try
    {
        await VerificationGroupRunner.Run(command, invalid, directory);
        throw new InvalidOperationException("Invalid suite list accepted");
    }
    catch (ArgumentException) { }
}
Console.WriteLine("Group failure aggregation, logs, cache isolation and argument validation passed.");
return 0;
