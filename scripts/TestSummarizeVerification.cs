#!/usr/bin/env dotnet
#:property PublishAot=false
#:include Verification/FixtureFailures.cs
#:include CI/VerificationTimings.cs

using System.Text.Json.Nodes;

static JsonObject Record(string stage = "Proof", double seconds = 2, int exitCode = 0, string suite = "loops") => new()
{
    ["stage"] = stage, ["durationSeconds"] = seconds, ["exitCode"] = exitCode,
    ["suite"] = suite, ["transcript"] = "command.log", ["command"] = new JsonArray("lean", "Proof.lean")
};

static string Decision(string kind, string script)
{
    var record = Record("Selecting fixture build", 0.125);
    record["command"] = new JsonArray(kind, script);
    return record.ToJsonString();
}

static void Require(bool condition)
{
    if (!condition) throw new InvalidOperationException("Timing regression failed");
}

var directory = Path.Combine(Path.GetTempPath(), "leancil-timings-" + Guid.NewGuid().ToString("N"));
var originalSummary = Environment.GetEnvironmentVariable("GITHUB_STEP_SUMMARY");
Directory.CreateDirectory(directory);
try
{
    var path = Path.Combine(directory, "stages.jsonl");
    var first = Record();
    first["futureProperty"] = new JsonObject { ["nested"] = new JsonArray(1, "preserved") };
    File.WriteAllText(path, string.Join('\n', new[] { first, Record(seconds: 3, exitCode: 1), Record(suite: "core") }.Select(record => record.ToJsonString())));
    var records = VerificationTimings.Collect(directory);
    Require(records.Count == 3 && records.All(record => JsonNode.DeepEquals(record["command"], new JsonArray("lean", "Proof.lean"))));
    Require(records[1]["traceLine"]!.GetValue<int>() == 2 && JsonNode.DeepEquals(records[0]["futureProperty"], first["futureProperty"]));
    var groups = VerificationTimings.Summarize(records);
    Require(groups[0].Suite == "loops" && groups[0].DurationSeconds == 5 && groups[0].Failures == 1);
    VerificationTimings.Run(["--root", directory, "--output", Path.Combine(directory, "summary.json"), "--markdown", Path.Combine(directory, "summary.md")]);
    var saved = JsonNode.Parse(File.ReadAllText(Path.Combine(directory, "summary.json")))!;
    Require(saved["stages"]![0]!["stage"]!.GetValue<string>() == "Proof" && JsonNode.DeepEquals(saved["records"]![0]!["futureProperty"], first["futureProperty"]));
    Console.WriteLine("PASS preserves all records and aggregates by suite and stage");

    var report = VerificationTimings.Markdown(VerificationTimings.Summarize([Record("Suite loops", 20), Record("Proof", 10)]), 2);
    Require(report.Contains("overlap") && report.Contains("must not be added") && report.Contains("intentionally rejected"));
    Console.WriteLine("PASS nested stages do not claim wall time");

    Require(VerificationTimings.Markdown([], 0).Contains("No completed stage timings"));
    Console.WriteLine("PASS missing stages are not reported as success");

    foreach (var value in new[] { "{", Record(seconds: -1).ToJsonString(), Record().ToJsonString().Replace("\"durationSeconds\":2", "\"durationSeconds\":NaN"),
        Record().ToJsonString().Replace("\"durationSeconds\":2", "\"durationSeconds\":true"), "{\"stage\":\"Proof\"}", "[]", "null" })
    {
        File.WriteAllText(path, value);
        var rejected = false;
        try { VerificationTimings.Collect(directory); }
        catch (FormatException error) when (error.Message.Contains("stages.jsonl:1")) { rejected = true; }
        Require(rejected);
    }
    Console.WriteLine("PASS corrupt and invalid records fail explicitly");

    groups = VerificationTimings.Summarize(Enumerable.Range(0, 40).Select(index => Record(stage: $"Proof {index}")));
    Require(groups.Count == 40 && VerificationTimings.Markdown(groups, 40).Split("| loops |").Length - 1 == 20);
    Console.WriteLine("PASS summary is bounded without dropping structured stages");

    File.Delete(path);
    var traces = Directory.CreateDirectory(Path.Combine(directory, "verification-traces")).FullName;
    path = Path.Combine(traces, "stages.jsonl");
    var suiteFile = Path.Combine(directory, VerificationGroupRunner.SuiteRunsFile);
    var output = Path.Combine(directory, "summary.json");
    var markdown = Path.Combine(directory, "summary.md");
    var step = Path.Combine(directory, "step.md");
    Environment.SetEnvironmentVariable("GITHUB_STEP_SUMMARY", step);
    JsonNode Summarize(string root, params string[] arguments)
    {
        VerificationTimings.Run(["--root", root, "--output", output, "--markdown", markdown, .. arguments]);
        return JsonNode.Parse(File.ReadAllText(output))!;
    }
    File.WriteAllText(suiteFile, """
        [
          {"suite":"loops","startedAtUtc":"2026-01-01T00:00:00Z","exitCode":3,"durationSeconds":12.5},
          {"suite":"core","startedAtUtc":"2026-01-01T00:01:00Z","exitCode":0},
          {"suite":"missing","startedAtUtc":"2026-01-01T00:02:00Z","exitCode":null,"durationSeconds":0.1}
        ]
        """);
    var build = Record("Building Local.cs", seconds: 4, exitCode: 1);
    build["command"] = new JsonArray("dotnet", "build", "Local.cs", "-c", "Release");
    File.WriteAllLines(path, [Decision("shared", "Shared.cs"), Decision("source", "Local.cs"), build.ToJsonString(),
        Decision("inline", "Entry.cs"), Record("Suite loops", seconds: 7).ToJsonString()]);
    saved = Summarize(traces, "--runs", suiteFile, "--github-summary");
    var suiteRuns = saved["suiteGroups"]![0]!["runs"]!.AsArray();
    Require(saved["suiteGroups"]![0]!["runsFile"]!.GetValue<string>() == VerificationGroupRunner.SuiteRunsFile &&
        suiteRuns.Count == 3 && suiteRuns[0]!["durationSeconds"]!.GetValue<double>() == 12.5 &&
        suiteRuns[0]!["exitCode"]!.GetValue<int>() == 3 && suiteRuns[1]!["durationSeconds"] is null &&
        suiteRuns[2]!["exitCode"] is null);
    var counts = saved["fixtureCounts"]![0]!;
    Require(counts["shared"]!.GetValue<int>() == 1 && counts["source"]!.GetValue<int>() == 1 &&
        counts["inline"]!.GetValue<int>() == 1 && counts["timedBuilds"]!.GetValue<int>() == 1 &&
        counts["buildSeconds"]!.GetValue<double>() == 4 && counts["lookupSeconds"]!.GetValue<double>() == 0.375);
    var text = File.ReadAllText(markdown);
    Require(text.Contains("| loops | failed | 12.5 |") && text.Contains("| core | passed | unavailable |") &&
        text.Contains("| missing | could not start | 0.1 |") &&
        text.Contains("| loops | 1 | 1 | 1 | 0 | 0.375 | 1 | 4.000 |"));
    Require(!File.ReadAllText(step).Contains("Wall seconds") && File.ReadAllText(step).Contains("Lookup seconds"));
    File.Delete(step);
    Console.WriteLine("PASS suite outcomes, legacy wall times and separate fixture costs in JSON and Markdown");

    var other = Directory.CreateDirectory(Path.Combine(directory, "rerun")).FullName;
    File.Copy(suiteFile, Path.Combine(other, VerificationGroupRunner.SuiteRunsFile));
    var nested = Directory.CreateDirectory(Path.Combine(other, "verification-traces", "child")).FullName;
    File.WriteAllText(Path.Combine(nested, "stages.jsonl"), Decision("source", "Local.cs"));
    saved = Summarize(directory, "--github-summary");
    var attempts = saved["fixtureCounts"]!.AsArray();
    Require(saved["suiteGroups"]!.AsArray().Count == 2 && attempts.Count == 2 &&
        JsonNode.DeepEquals(counts, attempts[0]) && attempts[1]!["artifact"]!.GetValue<string>() == "rerun" &&
        attempts[1]!["source"]!.GetValue<int>() == 1 && attempts[1]!["timedBuilds"]!.GetValue<int>() == 0 &&
        attempts[1]!["buildSeconds"] is null);
    text = File.ReadAllText(markdown);
    Require(File.ReadAllText(step) == text &&
        text.Contains("| . | loops | failed | 12.5 |") && text.Contains("| rerun | loops | failed | 12.5 |") &&
        text.Contains("| . | loops | 1 | 1 | 1 | 0 | 0.375 | 1 | 4.000 |") &&
        text.Contains("| rerun | loops | 0 | 1 | 0 | 0 | 0.125 | 0 | — |"));
    File.Delete(suiteFile);
    saved = Summarize(traces, "--runs", suiteFile);
    Require(saved["suiteGroups"]!.AsArray().Count == 0 && saved["fixtures"]!.AsArray().Count == 3);
    Console.WriteLine("PASS incomplete attempts retain their decisions without borrowing another build or result");

    File.WriteAllText(suiteFile, "[]");
    File.WriteAllLines(path, [build.ToJsonString(), Decision("source", "Local.cs"), build.ToJsonString(),
        Decision("source", "Local.cs")]);
    saved = Summarize(traces, "--runs", suiteFile);
    var preparations = saved["fixtures"]!.AsArray();
    Require(!File.ReadAllText(markdown).Contains("Wall seconds") && preparations.Count == 2 &&
        preparations[0]!["buildSeconds"]!.GetValue<double>() == 4 && preparations[1]!["buildSeconds"] is null &&
        saved["fixtureCounts"]![0]!["timedBuilds"]!.GetValue<int>() == 1);
    Console.WriteLine("PASS repeated preparations each own only the subsequent builds for that script");

    foreach (var invalid in new[] { "{", """[{"suite":"missing","exitCode":1}]""",
        """[{"suite":"negative","startedAtUtc":"2026-01-01T00:00:00Z","durationSeconds":-1}]""" })
    {
        File.WriteAllText(suiteFile, invalid);
        var rejected = false;
        try { Summarize(traces, "--runs", suiteFile); }
        catch (FormatException error) when (error.Message.Contains(suiteFile)) { rejected = true; }
        Require(rejected);
    }
    Console.WriteLine("PASS malformed suite results name their source file");
    Console.WriteLine("All 9 timing summary checks passed.");
}
finally
{
    Environment.SetEnvironmentVariable("GITHUB_STEP_SUMMARY", originalSummary);
    Directory.Delete(directory, true);
}
