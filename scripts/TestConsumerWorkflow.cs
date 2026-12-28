#!/usr/bin/env dotnet
#:property PublishAot=false
#:include CI/ConsumerJobs.cs

using System.Diagnostics;
using System.Text.Json;
using System.Text.Json.Nodes;

// Use the compiled CLI's planner and results check. The caller workflow separately runs the proofs.
var root = Directory.GetCurrentDirectory();
var tool = Path.Combine(root, "Extractor", "bin", "Nethermind.LeanCIL.dll");
using var git = Process.Start(new ProcessStartInfo("git", "rev-parse HEAD") { RedirectStandardOutput = true })!;
var revision = git.StandardOutput.ReadToEnd().Trim();
git.WaitForExit();
if (git.ExitCode != 0) throw new InvalidDataException("Missing caller revision.");
var scratch = Path.Combine(root, "artifacts", "consumer-jobs-" + Guid.NewGuid().ToString("N"));
const string fixture = "Examples/Gates/leancil.gates.json";
var downloads = Path.Combine(scratch, "downloads");
Directory.CreateDirectory(downloads);
var second = Path.Combine(scratch, "regression.json");
File.WriteAllText(second, JsonSerializer.Serialize(new
{
    schema = 1, proofRoot = ".", outputRoot = "output",
    gates = new[] { new
    {
        name = "second", assembly = "unused.dll", method = "Fixture.Arithmetic::Add(ulong,ulong)",
        proof = "Add.lean", theorem = "Addition.correct", profiles = new[] { "scalar" }
    } }
}));

static void Expect(bool accepted, string name)
{
    if (!accepted) throw new InvalidOperationException("Unexpected workflow outcome: " + name);
    Console.WriteLine("PASS " + name);
}

// TestLibraryArchive covers bad archive and manifest bytes. Check the workflow authenticates
// those bytes with producer outputs before invoking the consumer or its proof code.
var workflow = File.ReadAllText(Path.Combine(root, ".github/workflows/consumer.yml"));
int restore = workflow.IndexOf("uses: ./leancil/.github/actions/restore-library", StringComparison.Ordinal);
int run = workflow.IndexOf("uses: ./leancil/.github/actions/run-shard", StringComparison.Ordinal);
Expect(restore >= 0 && restore < run &&
    workflow[restore..run].Contains("archive-sha256: ${{ needs.plan.outputs.archive-sha256 }}") &&
    workflow[restore..run].Contains("manifest-sha256: ${{ needs.plan.outputs.manifest-sha256 }}") &&
    !workflow.Contains("continue-on-error"), "library digest validation precedes the consumer build");
var restoreAction = File.ReadAllText(Path.Combine(root, ".github/actions/restore-library/action.yml"));
var workerAction = File.ReadAllText(Path.Combine(root, ".github/actions/run-shard/action.yml"));
Expect(!restoreAction.Contains("GITHUB_ENV") && !workerAction.Contains("GITHUB_ENV") &&
    workflow[run..].Contains("library: ${{ runner.temp }}/library") &&
    workflow[run..].Contains("manifest-sha256: ${{ needs.plan.outputs.manifest-sha256 }}") &&
    workerAction.Contains("LEANCIL_CERTIFIED_LIBRARY: ${{ inputs.library }}") &&
    workerAction.Contains("LEANCIL_CERTIFIED_LIBRARY_SHA256: ${{ inputs.manifest-sha256 }}"),
    "the worker receives the library and expected digest directly");
Expect(workflow.Contains("AUDIT_PREFIXES: ${{ inputs.audit-prefixes }}") &&
    workflow[run..].Contains("audit-prefixes: ${{ inputs.audit-prefixes }}") &&
    workerAction.Contains("AUDIT_PREFIXES: ${{ inputs.audit-prefixes }}"),
    "the planner and worker receive the same audit prefixes");
Expect(ConsumerJobs.AuditPrefixes("", "", "") is [] &&
    ConsumerJobs.AuditPrefixes("Proofs", "Lib", "") is ["Lib"] &&
    ConsumerJobs.AuditPrefixes("Proofs", "Lib", " Model\r\n\n Proof\n") is ["Model", "Proof"],
    "audit prefixes default to the module or use the nonempty lines");
foreach (var (project, module, prefixes) in new[] { ("", "", "Model"), ("Proofs", "", ""), ("Proofs", "Lib", " \n") })
{
    try { ConsumerJobs.AuditPrefixes(project, module, prefixes); }
    catch (InvalidDataException) { continue; }
    throw new InvalidOperationException("Incomplete supporting audit accepted.");
}
Expect(workflow.Contains("max-parallel: ${{ inputs.max-parallel }}") &&
    workflow.Contains("GROUP_COUNT: ${{ inputs.groups }}") &&
    workflow.Contains("timeout-minutes: ${{ inputs.group-timeout }}") &&
    workflow.Contains("GROUP_TIMEOUT: ${{ inputs.group-timeout }}") &&
    workflow.Contains("matrix-result: ${{ needs.shard.result }}") &&
    workflow.Contains("needs: [plan, shard]"), "bounded matrix and mandatory result");
Expect(workflow.Contains("BASE_SHA: ${{ github.event.pull_request.base.sha }}") &&
    workflow.Contains("HEAD_SHA: ${{ github.event.pull_request.head.sha }}") &&
    workflow.Contains("inputs.changed && github.event_name == 'pull_request' && '0' || '1'") &&
    workflow.ReplaceLineEndings("\n").Contains("needs: plan\n    if: needs.plan.outputs.has-work == 'true'") &&
    workflow.Contains("if: always()") && workflow.Contains("RESULT: ${{ needs.plan.result }}"),
    "pull request history is available and the final check runs on an empty matrix");
int prepare = workflow.IndexOf("if: inputs.changed && github.event_name == 'pull_request' && " +
    "inputs.before-plan != ''", StringComparison.Ordinal);
int planStep = workflow.IndexOf("id: plan", StringComparison.Ordinal);
Expect(prepare >= 0 && prepare < planStep &&
    workflow[prepare..planStep].Contains("working-directory: consumer") &&
    workflow[prepare..planStep].Contains("BEFORE_PLAN: ${{ inputs.before-plan }}") &&
    workflow[prepare..planStep].Contains("bash -eo pipefail -c \"$BEFORE_PLAN\""),
    "prebuilt assemblies can be prepared before changed-file selection");

// Run the workflow's actual Bash step against a local results file.
var yaml = workflow.ReplaceLineEndings("\n");
int upload = yaml.IndexOf("path: ${{ runner.temp }}/report/results.json", StringComparison.Ordinal);
int hook = yaml.IndexOf("if: success() && matrix.group != 'audit' && inputs.after-group != ''",
    StringComparison.Ordinal);
Expect(upload > run && hook > upload && yaml[hook..].Contains("working-directory: consumer") &&
    yaml[hook..].Contains("LEANCIL_RESULTS: ${{ runner.temp }}/report/results.json") &&
    yaml[hook..].Contains("AFTER_GROUP: ${{ inputs.after-group }}"),
    "only successful groups run the consumer check after results upload");
const string block = "        run: |\n";
int start = yaml.IndexOf(block, hook, StringComparison.Ordinal) + block.Length;
var commands = string.Join('\n', yaml[start..].Split('\n').TakeWhile(line =>
    line.StartsWith("          ", StringComparison.Ordinal)).Select(line => line[10..]));
void AfterGroup(string script, bool passes)
{
    const string file = "group results.json";
    File.WriteAllText(Path.Combine(scratch, file), "verified");
    var bash = OperatingSystem.IsWindows() ? "C:/Program Files/Git/bin/bash.exe" : "bash";
    ProcessStartInfo check = new(bash)
    {
        WorkingDirectory = scratch,
        ArgumentList = { "-eo", "pipefail", "-c", commands },
        Environment = { ["AFTER_GROUP"] = script, ["LEANCIL_RESULTS"] = file }
    };
    using var process = Process.Start(check) ?? throw new InvalidOperationException("Could not start Bash");
    process.WaitForExit();
    Expect((process.ExitCode == 0) == passes, "after-group " + script);
}
AfterGroup("test \"$(cat \"$LEANCIL_RESULTS\")\" = verified", true);
AfterGroup("false\ntrue", false);
AfterGroup("false | true", false);
AfterGroup("echo changed > \"$LEANCIL_RESULTS\"", false);

string Check(string name, bool expected, string matrix = "success", bool multiple = false,
    string? fault = null, bool audit = false, string costs = "")
{
    var work = Path.Combine(scratch, name);
    string plans = Path.Combine(work, "plans");
    var jobs = new ConsumerJobs(tool, root, plans, revision);
    string extra = multiple ? Path.GetRelativePath(root, second) : "";
    var matrixJobs = jobs.Plan(fixture, extra, 1, costs, "add", audit);
    if (matrixJobs.Length != 1 + (multiple ? 1 : 0) + (audit ? 1 : 0))
        throw new InvalidOperationException("Wrong matrix size: " + matrixJobs.Length);
    var catalogs = JsonNode.Parse(File.ReadAllText(Path.Combine(plans, "schedule.json")))!["catalogs"]!.AsArray();
    for (int index = 0; index < catalogs.Count; index++)
    {
        if (fault == "missing" && index == 0) continue;
        int number = fault == "swapped" ? 2 - index : index + 1;
        var directory = Path.Combine(downloads, name, matrixJobs.Length == 1 ? "" : $"row-{number}-job-1");
        Directory.CreateDirectory(directory);
        var plan = catalogs[index]!["plan"]!;
        var rows = plan["selected"]!.AsArray().Select(id => new
        {
            id = id!.GetValue<string>(), elapsedSeconds = 3.0,
            status = id.GetValue<string>().EndsWith("/subtract", StringComparison.Ordinal)
                ? fault == "failed" ? "failed" : "rejected" : "verified"
        }).ToArray();
        if (fault == "duplicate") rows = [.. rows, rows[0]];
        File.WriteAllText(Path.Combine(directory, "results.json"), JsonSerializer.Serialize(new
        {
            manifest = plan["manifest"], revision = fault == "stale" ? "stale" : revision, rows
        }));
    }
    string output = Path.Combine(work, "merged");
    if (fault == "extra") File.WriteAllText(Path.Combine(downloads, name, "unexpected.json"), "{}");
    if (audit && fault != "missing audit")
    {
        string directory = Directory.CreateDirectory(Path.Combine(downloads, name, "row-0-audit")).FullName;
        File.WriteAllText(Path.Combine(directory, "results.json"), JsonSerializer.Serialize(new { count = 1 }));
    }
    string summary = Path.Combine(work, "summary.md");
    int exit = jobs.Require(Path.Combine(downloads, name), "row-", output, summary, matrix);
    var report = JsonNode.Parse(File.ReadAllText(Path.Combine(output, "results.json")))!;
    var status = fault switch { "missing" => "MISSING", "failed" => "failed", _ => "rejected" };
    Expect((exit == 0) == expected && report["passed"]!.GetValue<bool>() == expected &&
        (fault is "swapped" or "duplicate" or "stale" ||
            File.ReadAllText(summary).Contains(status, StringComparison.Ordinal)), name);
    return Path.GetRelativePath(root, Path.Combine(output, "costs"));
}

var previous = Check("single archive", true);
Check("plan again with timings", true, costs: previous);
Check("regression manifest", true, multiple: true);
foreach (var status in new[] { "skipped", "cancelled", "failure", "" })
    Check("matrix " + (status == "" ? "unknown" : status), false, matrix: status);
foreach (var fault in new[] { "missing", "failed", "swapped", "duplicate", "stale", "extra" })
    Check(fault, false, multiple: true, fault: fault);
Check("missing supporting audit", false, audit: true, fault: "missing audit");
Check("supporting audit", true, audit: true);

// Each worker sees one row. Only the final check sees the evidence that can discharge the caller.
var calls = Path.Combine(scratch, "calls.json");
File.WriteAllText(calls, JsonSerializer.Serialize(new
{
    schema = 1, proofRoot = ".", outputRoot = "calls",
    selection = new { all = new[] { "Shared" }, ignore = new[] { "Benchmarks" } },
    gates = new[] { "caller", "callee" }.Select(name => new
    {
        name, assembly = "unused.dll", method = $"Fixture.Arithmetic::{name}(ulong,ulong)",
        proof = name + ".lean", theorem = name + ".correct", profiles = new[] { "scalar" }
    })
}));
void CheckComposition(string name, bool passes, string expected)
{
    var work = Path.Combine(scratch, name);
    var jobs = new ConsumerJobs(tool, root, work, revision);
    jobs.Plan(Path.GetRelativePath(root, calls), "", 2, "", "", false);
    var plan = JsonNode.Parse(File.ReadAllText(Path.Combine(work, "schedule.json")))!["catalogs"]![0]!["plan"]!;
    var digest = new string('a', 64);
    var input = Path.Combine(work, "downloads");
    foreach (var group in plan["groups"]!.AsArray())
    {
        string id = group!["rows"]!.AsArray().Single()!.GetValue<string>();
        bool caller = id == "caller/scalar/production";
        var contract = new
        {
            identity = "Fixture", implementationSha256 = digest, token = 1, profile = "scalar",
            contract = "sum", kind = "method", assumptionsSha256 = digest, modulesDigest = digest,
            profileDigest = digest, libraryKey = digest, pins = new[] { "Fixture=" + digest },
            closureDigest = !caller && name == "different closure" ? new string('b', 64) : digest
        };
        var row = new
        {
            id, variant = "production", elapsedSeconds = 2.5,
            status = caller ? name == "split" ? "verified-assuming" : "verified-composed"
                : name == "failed callee" ? "failed" : "verified",
            assumes = caller ? new[] { contract } : null, proves = caller ? null : contract
        };
        var directory = Directory.CreateDirectory(Path.Combine(input, "row-1-" + group["id"])).FullName;
        File.WriteAllText(Path.Combine(directory, "results.json"), JsonSerializer.Serialize(new
        {
            manifest = plan["manifest"], revision = !caller && name == "foreign callee" ? "stale" : revision,
            rows = !caller && name == "duplicate callee" ? new[] { row, row } : [row]
        }));
    }
    var output = Path.Combine(work, "merged");
    var summary = Path.Combine(work, "summary.md");
    var exit = jobs.Require(input, "row-", output, summary, "success");
    var report = JsonNode.Parse(File.ReadAllText(Path.Combine(output, "results.json")))!;
    var catalog = report["catalogs"]![0]!;
    var costs = JsonNode.Parse(File.ReadAllText(Path.Combine(output, "costs", "1.json")))!;
    Expect((exit == 0) == passes && report["passed"]!.GetValue<bool>() == passes &&
        catalog["coverage"]![expected]!.GetValue<int>() == 1 &&
        JsonNode.DeepEquals(costs, catalog["results"]) &&
        costs["rows"]![0]!["id"]!.GetValue<string>() == "caller/scalar/production" &&
        costs["rows"]![0]!["status"]!.GetValue<string>() == expected &&
        File.ReadAllText(summary).Contains($"| caller/scalar/production | {expected} | 2.5 |"), name);
}
CheckComposition("split", true, "verified-composed");
CheckComposition("different closure", true, "verified-assuming");
foreach (var name in new[] { "failed callee", "foreign callee", "duplicate callee" })
    CheckComposition(name, false, "verified-assuming");

foreach (int limit in new[] { -1, 0, 257 })
{
    var jobs = new ConsumerJobs(tool, root, scratch, revision);
    try { jobs.Plan(fixture, "", limit, "", "", false); }
    catch (InvalidDataException) { continue; }
    throw new InvalidOperationException("Invalid job limit accepted: " + limit);
}
Console.WriteLine("PASS invalid parallelism rejected");

var many = Path.Combine(scratch, "many.json");
File.WriteAllText(many, JsonSerializer.Serialize(new
{
    schema = 1, proofRoot = ".", outputRoot = "many",
    gates = Enumerable.Range(1, 256).Select(index => new
    {
        name = "sum" + index, assembly = "unused.dll", method = "Fixture.Arithmetic::Add(ulong,ulong)",
        proof = "Add.lean", theorem = "Addition.correct", profiles = new[] { "scalar" }
    })
}));
var planner = new ConsumerJobs(tool, root, scratch, revision);
int Workers(int groups, bool audit = false, int parallel = 4, string extra = "")
{
    var plan = planner.Plan(Path.GetRelativePath(root, many), extra, parallel, "", "", audit, groups);
    return plan.Length;
}
Expect(Workers(0) == 4 && Workers(8) == 8 && Workers(2) == 2, "group count independent of parallelism");
Expect(Workers(8, true, extra: fixture) == 10 && Workers(255, true) == 256, "catalog and audit matrix sizes");
foreach (var (groups, audit, parallel) in new[] { (-1, false, 4), (257, false, 4), (256, true, 4), (8, false, 0) })
{
    try { Workers(groups, audit, parallel); }
    catch (InvalidDataException) { continue; }
    throw new InvalidOperationException($"Accepted {groups} groups, audit={audit} and max-parallel={parallel}.");
}
Console.WriteLine("PASS invalid group count, parallelism and combined matrix rejected");

var manifest = Path.GetRelativePath(root, calls);
string Changed(string path) => Path.GetRelativePath(root, Path.Combine(scratch, path));
File.WriteAllText(Path.Combine(scratch, "Source.cs"), "class Source {}");
Expect(planner.Plan(manifest, "", 2, "", "", false, changed: [Changed("Source.cs")]).Length == 2 &&
    !Directory.Exists(Path.Combine(scratch, "calls")),
    "missing prebuilt assemblies select all candidates without starting extraction");
var ignored = Changed("Benchmarks/Time Add.cs");
var shared = Changed("Shared/build.props");
File.WriteAllText(Path.Combine(scratch, "caller.lean"), "/-! Source for changed-file selection. -/\n");
Expect(planner.Plan(manifest, "", 2, "", "", false, changed: [Changed("caller.lean")]) is [{ catalog: 1 }] &&
    planner.Plan(manifest, "", 2, "", "", false, changed: [shared, ignored]).Length == 2,
    "a changed proof selects one row and a shared input selects both");
Expect(planner.Plan(manifest, fixture, 2, "", "", true, changed: ["Examples/Gates/Proofs/Add.lean"])
    is [{ catalog: 2 }, { group: "audit" }], "a regression catalog still selects work and the audit");

// The base branch advances independently. The PR only renames a file.
var checkout = Directory.CreateDirectory(Path.Combine(scratch, "checkout")).FullName;
string Git(params string[] arguments)
{
    var start = new ProcessStartInfo("git")
    {
        WorkingDirectory = checkout, RedirectStandardOutput = true,
        ArgumentList = { "-c", "user.name=Test", "-c", "user.email=test@example.invalid", "-c", "commit.gpgSign=false" }
    };
    foreach (var argument in arguments) start.ArgumentList.Add(argument);
    using var process = Process.Start(start)!;
    var output = process.StandardOutput.ReadToEnd();
    process.WaitForExit();
    if (process.ExitCode != 0) throw new InvalidOperationException("git " + string.Join(' ', arguments));
    return output.Trim();
}
string Commit(string message)
{
    Git("add", "--all");
    Git("commit", "-q", "-m", message);
    return Git("rev-parse", "HEAD");
}
Git("init", "-q");
const string before = "First proof.lean", after = "-New proof.lean";
File.WriteAllText(Path.Combine(checkout, before), "original");
var fork = Commit("common");
File.WriteAllText(Path.Combine(checkout, "base.txt"), "base");
var target = Commit("base only");
Git("checkout", "-q", "--detach", fork);
File.Move(Path.Combine(checkout, before), Path.Combine(checkout, after));
var head = Commit("rename");
var changes = new ConsumerJobs(tool, checkout, scratch, head);
string[] Diff(string from, string to) => changes.ChangedPaths(true, "pull_request", from, to);
Expect(Diff(target, head).Order(StringComparer.Ordinal).SequenceEqual([after, before]),
    "the PR diff includes both sides of the rename and omits changes exclusive to the base");
Expect(Diff(head, head).Length == 0 && Diff(new string('f', 40), head).Length == 0 &&
    changes.ChangedPaths(false, "pull_request", target, head).Length == 0,
    "an empty, unavailable or disabled diff leaves all rows eligible");
for (int index = 0; index < 200; index++)
    File.WriteAllText(Path.Combine(checkout, new string('a', 90) + index), "large");
Expect(Diff(target, Commit("large")).Length == 0, "an oversized diff is discarded in full");

foreach (var source in new[] { "push", "workflow_dispatch", "pull_request" })
{
    var paths = planner.ChangedPaths(true, source, "", revision);
    Expect(paths.Length == 0 && planner.Plan(manifest, "", 2, "", "", false, changed: paths).Length == 2,
        source + " without a usable diff selects every row");
}
try
{
    planner.Plan(manifest, "", 2, "", "absent", false, changed: [ignored]);
    throw new InvalidDataException("Unknown prefix passed changed-file selection.");
}
catch (InvalidOperationException error) when (error.Message.StartsWith("Planning failed", StringComparison.Ordinal)) { }

void EmptySelection(string matrix, bool success)
{
    var work = Path.Combine(scratch, "empty-" + matrix);
    var jobs = new ConsumerJobs(tool, root, work, revision);
    var include = jobs.Plan(manifest, "", 2, "", "caller", true, changed: [ignored]);
    var output = Path.Combine(work, "merged");
    var summary = Path.Combine(work, "summary.md");
    int exit = jobs.Require(Path.Combine(work, "missing"), "row-", output, summary, matrix);
    var report = JsonNode.Parse(File.ReadAllText(Path.Combine(output, "results.json")))!;
    Expect(include.Length == 0 && (exit == 0) == success && report["passed"]!.GetValue<bool>() == success &&
        report["catalogs"]![0]!["selected"]!.AsArray().Count == 0 &&
        File.ReadAllText(summary).Contains("No rows were selected"), "no selected rows with matrix " + matrix);
}
EmptySelection("skipped", true);
EmptySelection("cancelled", false);
EmptySelection("failure", false);
