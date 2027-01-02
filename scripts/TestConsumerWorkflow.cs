#!/usr/bin/env dotnet
#:property PublishAot=false
#:include Verification/FixtureFailures.cs
#:include CI/ConsumerJobs.cs
#:include CI/ConsumerHooks.cs
#:include CI/ConsumerArtifacts.cs
#:include CI/ConsumerReuse.cs
#:include CI/ActionsApi.cs
#:include CI/CertifiedLibraryDonor.cs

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
var optional = workflow.ReplaceLineEndings("\n").Split("\n      - ")
    .Where(step => step.Contains("continue-on-error")).ToArray();
Expect(optional.Select(step => step.Split('\n')[0]).SequenceEqual(["id: cached-library", "id: cached-support"]) &&
    optional.All(step => step.Contains("uses: actions/download-artifact@") &&
        step.Contains("digest-mismatch: error")) &&
    workflow.Contains("steps.cached-library.outcome == 'success' && steps.lookup.outputs.manifest-sha256") &&
    workflow.Contains("steps.cached-support.outcome == 'success' && needs.plan.outputs.support-sha256"),
    "only optional downloads can fail without failing the job and failed downloads supply no digests");
Expect(restore >= 0 && restore < run &&
    workflow[restore..run].Contains("archive-sha256: ${{ needs.plan.outputs.archive-sha256 }}") &&
    workflow[restore..run].Contains("manifest-sha256: ${{ needs.plan.outputs.manifest-sha256 }}") &&
    workflow.Contains("run: dotnet run --file scripts/ConsumerWorkflow.cs -- prepare") &&
    !workflow.Contains("--producer-replayed"), "library digest validation precedes the consumer build");
var restoreAction = File.ReadAllText(Path.Combine(root, ".github/actions/restore-library/action.yml"));
var workerAction = File.ReadAllText(Path.Combine(root, ".github/actions/run-shard/action.yml"));
Expect(restoreAction.Contains("scripts/LibraryArchive.cs -c Release -- restore-required") &&
    !restoreAction.Contains("GITHUB_ENV") && !workerAction.Contains("GITHUB_ENV") &&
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
Expect(workflow.Contains("PROJECT_FRAMEWORK: ${{ inputs.framework }}"),
    "the planner receives the primary project's target framework");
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
    workflow.Contains("if: always()") && workflow.Contains("if: needs.plan.result != 'success'"),
    "pull request history is available and the final check runs on an empty matrix");
int prepare = workflow.IndexOf("if: inputs.changed && github.event_name == 'pull_request' && " +
    "inputs.before-plan != ''", StringComparison.Ordinal);
int planStep = workflow.IndexOf("id: plan", StringComparison.Ordinal);
Expect(prepare >= 0 && prepare < planStep &&
    workflow[prepare..planStep].Contains("HOOK: ${{ inputs.before-plan }}") &&
    workflow[prepare..planStep].Contains("dotnet run --file scripts/ConsumerWorkflow.cs -- before-plan"),
    "prebuilt assemblies can be prepared before changed-file selection");
Expect(workerAction.Contains("HOOK: ${{ inputs.build }}") &&
    workerAction.Contains("dotnet run --file scripts/ConsumerWorkflow.cs -- build"),
    "the worker authenticates the library before running the consumer build");
Expect(workflow[run..].Contains("proof-root: ${{ inputs.proof-root }}") &&
    workerAction.Contains("PROOF_ROOT: ${{ inputs.proof-root }}") &&
    workerAction.IndexOf("-- build", StringComparison.Ordinal) <
        workerAction.IndexOf("-- run", StringComparison.Ordinal),
    "workers receive the package path before running the assigned group or audit");
int upload = workflow.IndexOf("path: ${{ runner.temp }}/report/results.json", StringComparison.Ordinal);
int hook = workflow.IndexOf("if: success() && matrix.group != 'audit' && inputs.after-group != ''",
    StringComparison.Ordinal);
Expect(upload > run && hook > upload &&
    workflow[hook..].Contains("LEANCIL_RESULTS: ${{ runner.temp }}/report/results.json") &&
    workflow[hook..].Contains("HOOK: ${{ inputs.after-group }}") &&
    workflow[hook..].Contains("dotnet run --file scripts/ConsumerWorkflow.cs -- after-group"),
    "only successful groups run the consumer check after results upload");

static void RejectHook(Action action, string name)
{
    try { action(); }
    catch (InvalidDataException) { Console.WriteLine("PASS " + name); return; }
    throw new InvalidOperationException("Expected refusal: " + name);
}

var consumer = Directory.CreateDirectory(Path.Combine(scratch, "consumer root")).FullName;
// Only the verifier SDK is installed by setup. A consumer may pin a different one.
File.WriteAllText(Path.Combine(consumer, "global.json"), """
    {"sdk":{"version":"8.0.999","rollForward":"disable"}}
    """);
const string script = "my checks/Run.cs";
Directory.CreateDirectory(Path.Combine(consumer, "my checks"));
File.WriteAllText(Path.Combine(consumer, script), """
    #:property PublishAot=false
    var path = Environment.GetEnvironmentVariable("LEANCIL_RESULTS");
    if ((args is ["before-plan"] or ["build"]) && string.IsNullOrEmpty(path))
    {
        File.WriteAllText(args[0], "ran");
        return 0;
    }
    if (args is not ["after-group"] || !Path.IsPathFullyQualified(path!)) return 2;
    switch (File.ReadAllText(path))
    {
        case "verified": return File.Exists("build") ? 0 : 3;
        case "change": File.WriteAllText(path, "changed"); return 0;
        default: return 19;
    }
    """);
foreach (var invalid in new[] { "../other.cs", Path.Combine(consumer, script), "run.cmd", "dotnet build", "a\nb.cs" })
    RejectHook(() => ConsumerHooks.Run(consumer, invalid, "before-plan"), "invalid hook path");
void CheckLinkedHooks()
{
    FileSystemInfo? fileLink = null, folderLink = null;
    try
    {
        fileLink = File.CreateSymbolicLink(Path.Combine(consumer, "linked.cs"), Path.Combine(consumer, script));
        folderLink = Directory.CreateSymbolicLink(Path.Combine(consumer, "linked"),
            Path.Combine(consumer, "my checks"));
        foreach (var linked in new[] { "linked.cs", "linked/Run.cs" })
            RejectHook(() => ConsumerHooks.Run(consumer, linked, "build"), "linked hook path " + linked);
    }
    catch (Exception error) when (OperatingSystem.IsWindows() && folderLink is null &&
        error is UnauthorizedAccessException or IOException)
    {
        Console.WriteLine("SKIP linked hooks: Windows did not permit symbolic links.");
    }
    finally
    {
        // The planner below scans the entire scratch directory and rejects linked sources.
        folderLink?.Delete();
        fileLink?.Delete();
    }
}
CheckLinkedHooks();
Expect(ConsumerHooks.Run(consumer, script, "before-plan") == 0 && File.Exists(Path.Combine(consumer, "before-plan")),
    "preparation runs at the consumer root");
var library = Directory.CreateDirectory(Path.Combine(scratch, "library")).FullName;
File.WriteAllBytes(Path.Combine(library, "cache-manifest.json"), [1, 2, 3]);
var digest = Convert.ToHexStringLower(System.Security.Cryptography.SHA256.HashData(new byte[] { 1, 2, 3 }));
RejectHook(() => ConsumerHooks.Build(consumer, script, library, new string('0', 64)), "incorrect manifest digest");
Expect(ConsumerHooks.Build(consumer, "", library, digest) == 0 && !File.Exists(Path.Combine(consumer, "build")),
    "no build on rejection or an empty input");

// Exercise the worker with a substitute resolver. No toolchain or network access is needed.
void CheckPackage()
{
    const string relative = "my proofs";
    var directory = Directory.CreateDirectory(Path.Combine(consumer, relative)).FullName;
    var package = new ConsumerHooks.Package(relative, root, revision);
    var marker = Path.Combine(consumer, "build");
    var manifest = Path.Combine(directory, "lake-manifest.json");
    var toolchain = Path.Combine(directory, "lean-toolchain");
    var configuration = Path.Combine(directory, "lakefile.toml");
    var libraryManifest = Path.Combine(library, "cache-manifest.json");
    var expected = File.ReadAllText(Path.Combine(root, "lean-toolchain")).Trim();
    int calls = 0;
    int Unexpected(ProcessStartInfo _) => throw new InvalidOperationException("Unexpected package resolution.");
    int Resolve(ProcessStartInfo start)
    {
        if (start.FileName != "lake" || start.UseShellExecute || start.WorkingDirectory != directory ||
            start.Environment["ELAN_TOOLCHAIN"] != expected || File.Exists(marker) ||
            !start.ArgumentList.SequenceEqual(["env", "lean", "--version"]))
            throw new InvalidOperationException("Unexpected resolver invocation.");
        calls++;
        return 0;
    }
    void Reject(string reason) => RejectHook(() =>
        ConsumerHooks.Build(consumer, script, library, digest, package, Unexpected), reason);
    foreach (var path in new[] { "../proofs", directory, "a\nb", "my proofs/../my proofs" })
        RejectHook(() => ConsumerHooks.Build(consumer, "", library, digest,
            package with { RelativePath = path }, Unexpected), "invalid proof-root");
    File.WriteAllText(toolchain, expected + "\r\n");
    Reject("missing manifest");
    File.WriteAllText(manifest, "{");
    Reject("malformed manifest");
    object Pin(string name, string rev, string type = "git") => new { name, rev, type, url = "local" };
    string Lock(params object[] packages) => JsonSerializer.Serialize(new
    {
        lakeDir = ".lake", packagesDir = ".lake/packages", packages
    });
    var verifier = Pin("leancil", revision);
    var pins = Lock(verifier, Pin("helper", new string('a', 40)));
    File.WriteAllText(manifest, pins);
    Reject("missing Lake configuration");
    File.WriteAllText(configuration, "name = \"caller\"\n");
    foreach (var invalid in new[]
    {
        Lock(), Lock(Pin("leancil", new string('b', 40))), Lock(verifier, verifier),
        Lock(verifier, Pin("helper", "main")), Lock(verifier, Pin("helper", revision, "path")),
        pins.Replace(".lake/packages", "../deps")
    })
    {
        File.WriteAllText(manifest, invalid);
        Reject("wrong or unpinned package dependencies");
    }
    File.WriteAllText(manifest, pins);
    File.Delete(toolchain);
    Reject("missing toolchain");
    File.WriteAllText(toolchain, "another version");
    Reject("different toolchain");
    File.WriteAllText(toolchain, expected + "\r\n");
    RejectHook(() => ConsumerHooks.Build(consumer, script, library, new string('0', 64), package, Unexpected),
        "authenticate library before package resolution");
    Expect(ConsumerHooks.Build(consumer, script, library, digest, package, _ => 17) == 17 && !File.Exists(marker),
        "failed package resolution stops the build");
    foreach (var file in new[] { manifest, toolchain, configuration, libraryManifest })
    {
        var original = File.ReadAllBytes(file);
        RejectHook(() => ConsumerHooks.Build(consumer, script, library, digest, package, start =>
        {
            File.AppendAllText(file, "\n");
            return Resolve(start);
        }), "changed " + Path.GetFileName(file));
        File.WriteAllBytes(file, original);
    }
    calls = 0;
    Expect(ConsumerHooks.Build(consumer, "", library, digest, package, Resolve) == 0 &&
        calls == 1 && !File.Exists(marker), "pinned package without a build hook");
    Expect(ConsumerHooks.Build(directory, "", library, digest, package with { RelativePath = "." }, Resolve) == 0 &&
        calls == 2, "package at the checkout root");
    File.Move(configuration, Path.Combine(directory, "lakefile.lean"));
    Expect(ConsumerHooks.Build(consumer, script, library, digest, package, Resolve) == 0 &&
        calls == 3 && File.Exists(marker), "optional build hook runs after package resolution");
    File.Delete(marker);
}
CheckPackage();
Expect(ConsumerHooks.Build(consumer, script, library, digest) == 0 && File.Exists(Path.Combine(consumer, "build")),
    "authenticated worker build");
var resultPath = Path.Combine(scratch, "group results.json");
File.WriteAllText(resultPath, "verified");
Expect(ConsumerHooks.CheckGroup(consumer, script, resultPath) == 0, "group check sees results and build outputs");
File.WriteAllText(resultPath, "failure");
Expect(ConsumerHooks.CheckGroup(consumer, script, resultPath) == 19, "group check propagates a failed C# program");
File.WriteAllText(resultPath, "change");
RejectHook(() => ConsumerHooks.CheckGroup(consumer, script, resultPath), "group check changed results");

void CheckFixture()
{
    const string source = "scripts/ConsumerFixture.cs";
    var folder = Directory.CreateDirectory(Path.Combine(scratch, "subtract variant")).FullName;
    var assembly = Path.Combine(scratch, "Subtract.dll");
    File.WriteAllBytes(assembly, [1, 2, 3]);
    File.WriteAllText(Path.Combine(folder, "identity.json"), JsonSerializer.Serialize(new
    {
        assemblyPath = "../Subtract.dll", assemblySha256 = digest
    }));
    File.WriteAllText(resultPath, JsonSerializer.Serialize(new
    {
        rows = new[] { new { status = "rejected", output = folder } }
    }));
    Expect(ConsumerHooks.CheckGroup(root, source, resultPath) == 0, "fixture checks the extracted assembly");
    File.WriteAllBytes(assembly, [3, 2, 1]);
    Expect(ConsumerHooks.CheckGroup(root, source, resultPath) != 0, "fixture rejects a changed assembly");

    int Report(string commit, string statement = "same", string refutation = "verified", string program = "passed")
    {
        object[] rows =
        [
            new { id = "add/scalar/production", status = "verified" },
            new { id = "add/scalar/subtract", status = "rejected", statement = new { status = statement },
                refutation = new { status = refutation }, program }
        ];
        File.WriteAllText(resultPath, JsonSerializer.Serialize(new
        {
            passed = true, revision = commit, catalogs = new[] { new { results = new { rows } } }
        }));
        using var process = Process.Start(new ProcessStartInfo("dotnet")
        {
            ArgumentList = { "run", "--file", source, "--", "report" },
            Environment = { ["GITHUB_SHA"] = revision, ["REPORT"] = resultPath }
        }) ?? throw new InvalidOperationException("Could not run the consumer fixture.");
        process.WaitForExit();
        return process.ExitCode;
    }

    Expect(Report(revision) == 0, "verified and refuted rows for this revision");
    Expect(Report("another revision") != 0 && Report(revision, statement: "changed") != 0 &&
        Report(revision, refutation: "failed") != 0 && Report(revision, program: "failed") != 0,
        "fixture refuses another revision, a changed statement or a failed comparison");
}
CheckFixture();

void CheckRestore()
{
    string first = new('a', 64), missing = new('b', 64), last = new('c', 64);
    var folder = Directory.CreateDirectory(Path.Combine(scratch, "support files")).FullName;
    string PathFor(string key) => Path.Combine(folder, key + ".json");
    foreach (var key in new[] { first, last }) File.WriteAllText(PathFor(key), "{}");
    foreach (var (fresh, group, keys, restoreFiles) in new[]
    {
        (false, "job-1", $"{first},{missing},{last}", true), (true, "job-1", first, false),
        (false, "audit", first, false), (false, "job-1", missing, false), (false, "job-1", "", false)
    })
    {
        var variables = new Dictionary<string, string?>
        {
            ["LEANCIL_CONSUMER_SUPPORT"] = "stale", ["LEANCIL_CONSUMER_SUPPORT_SHA256"] = "stale",
            ["LEANCIL_RESTORE_CONSUMER_SUPPORT"] = "true"
        };
        ConsumerReuse.Support(fresh, group, folder, keys, (key, value) => variables[key] = value);
        var paths = PathFor(first) + Path.PathSeparator + PathFor(last);
        Expect(variables["LEANCIL_CONSUMER_SUPPORT"] == (restoreFiles ? paths : null) &&
            variables["LEANCIL_CONSUMER_SUPPORT_SHA256"] == (restoreFiles ? first + "," + last : null) &&
            variables["LEANCIL_RESTORE_CONSUMER_SUPPORT"] == (restoreFiles ? "true" : null),
            "worker uses only available pairs for " + group + ", fresh=" + fresh);
    }
    RejectHook(() => ConsumerReuse.Support(false, "job-1", folder, "../outside", (_, _) => { }),
        "invalid support digest");

    void Prepare(string name, bool available, int restoreStatus, int replayStatus, int buildStatus, string[] order)
    {
        var temp = Directory.CreateDirectory(Path.Combine(scratch, name)).FullName;
        var output = Path.Combine(temp, "output");
        var candidate = Path.Combine(temp, "candidate");
        var attempted = new List<string>();
        int Run(string[] command)
        {
            if (command.SequenceEqual(["run", "--file", "scripts/LibraryArchive.cs", "-c", "Release", "--",
                "restore", Path.Combine(temp, "cached-library"), candidate, first, last]))
            {
                attempted.Add("restore");
                return restoreStatus;
            }
            if (command.SequenceEqual(["run", "--file", "scripts/PrepareLibrary.cs", "--",
                candidate, "--reuse", first]))
            {
                attempted.Add("replay");
                return replayStatus;
            }
            if (!command.SequenceEqual(["run", "--file", "scripts/PrepareLibrary.cs", "--",
                Path.Combine(temp, "library")]))
                throw new InvalidOperationException("Unexpected library command: " + string.Join(" ", command));
            attempted.Add("build");
            return buildStatus;
        }
        var status = ConsumerReuse.Prepare(temp, output, available ? first : "", last, Run);
        var expected = order[^1] == "replay" ? "candidate" : "library";
        Expect(status == buildStatus && attempted.SequenceEqual(order) &&
            (status == 0 ? File.ReadAllText(output) == "directory=" + expected + "\n" : !File.Exists(output)), name);
    }
    Prepare("authenticated library", true, 0, 0, 0, ["restore", "replay"]);
    Prepare("no successful download", false, 0, 0, 0, ["build"]);
    Prepare("invalid archive", true, 1, 0, 0, ["restore", "build"]);
    Prepare("replay refusal", true, 0, 1, 0, ["restore", "replay", "build"]);
    Prepare("fresh build fails", true, 0, 1, 7, ["restore", "replay", "build"]);
}
CheckRestore();

void CheckApi()
{
    const string path = "repos/owner/consumer/actions/runs/123";
    using var handler = new MetadataHandler();
    using var client = new HttpClient(handler);
    var api = new ActionsApi("owner/consumer", "fixture", client);
    Expect(api.Read(path).GetProperty("id").GetInt32() == 123 && handler.Count == 1, "Actions metadata via .NET");
    foreach (var invalid in new[] { "https://example.invalid/" + path, "repos/another/consumer/actions/runs" })
    {
        try { api.Read(invalid); }
        catch (InvalidOperationException) when (handler.Count == 1) { continue; }
        throw new InvalidOperationException("Foreign endpoint was not refused before the request.");
    }
    foreach (var status in new[] { System.Net.HttpStatusCode.Redirect, System.Net.HttpStatusCode.Forbidden })
    {
        handler.Status = status;
        var warnings = new List<string>();
        var result = CertifiedLibraryDonor.Available("lookup", () => new[] { api.Read(path) }, warnings.Add);
        Expect(result.Length == 0 && warnings.Count == 1 && !warnings[0].Contains("fixture"),
            "unavailable Actions metadata omits response and token for " + status);
    }
}
CheckApi();

void CheckSources()
{
    const string repository = "Owner/Consumer";
    string key = ConsumerArtifacts.Key(revision, "lean-a");
    string manifest = new('a', 64), archive = new('b', 64), first = new('c', 64), second = new('d', 64);
    string library = $"leancil-library-2-{key}-{manifest}-{archive}";
    string support = $"leancil-support-2-{key}-1-job-";
    JsonObject Run() => JsonSerializer.SerializeToNode(new
    {
        id = 80, workflow_id = 4, run_attempt = 2, @event = "push", head_branch = "main", head_sha = revision,
        status = "completed", conclusion = "success",
        repository = new { full_name = repository, id = 11 }, head_repository = new { full_name = repository }
    })!.AsObject();
    object FileEntry(int id, string name, bool expired = false, int run = 80, int repo = 11) => new
    {
        id, name, expired, workflow_run = new
        {
            id = run, repository_id = 11, head_repository_id = repo, head_branch = "main", head_sha = revision
        }
    };
    var producer = Run();
    var newer = Run();
    newer["id"] = 81;
    string? recent = null;
    bool listed = false;
    JsonElement Api(string path)
    {
        const string prefix = "repos/" + repository + "/actions/";
        if (path == prefix + "runs/90") return JsonSerializer.SerializeToElement(new { workflow_id = 4 });
        if (path == prefix + "runs/80") return JsonSerializer.SerializeToElement(producer);
        if (path == prefix + "workflows/4/runs?event=push&branch=main&status=success&per_page=5")
            return JsonSerializer.SerializeToElement(new
            {
                workflow_runs = recent is null ? new[] { producer } : new[] { newer, producer }
            });
        listed = true;
        if (path == prefix + "runs/81/artifacts?per_page=100&page=1")
            return JsonSerializer.SerializeToElement(new
            {
                total_count = 1, artifacts = new[] { FileEntry(201, recent!, run: 81) }
            });
        if (path == prefix + "runs/80/artifacts?per_page=100&page=1")
            return JsonSerializer.SerializeToElement(new
            {
                total_count = 109, artifacts = Enumerable.Range(1, 100).Select(i => FileEntry(i, "other-" + i))
            });
        if (path != prefix + "runs/80/artifacts?per_page=100&page=2") throw new InvalidDataException(path);
        return JsonSerializer.SerializeToElement(new
        {
            total_count = 109,
            artifacts = new[]
            {
                FileEntry(101, library, expired: true), FileEntry(102, library, run: 81),
                FileEntry(103, library, repo: 12), FileEntry(104, library.Replace("library-2-", "library-1-")),
                FileEntry(105, library), FileEntry(106, support + "1-" + first),
                FileEntry(107, support + "2-" + second), FileEntry(108, support + "3-" + first),
                FileEntry(109, support + "4-" + archive + "\n")
            }
        });
    }
    var lookup = new ConsumerArtifacts(repository, Api);
    var found = lookup.Find(90, key, true, true);
    var requested = new ConsumerArtifacts.Library(80, 105, manifest, archive);
    Expect(found.Library == requested && found.Support is { Run: 80, Ids: [106, 107] } &&
        found.Support.Digests.SequenceEqual([first, second]), "trusted artifact names bind both digests and support");
    Expect(lookup.Find(90, ".*", true, true) is { Library: null, Support: null },
        "metacharacters in the key cannot match unrelated artifacts");
    var originalLibrary = library;
    var originalSupport = support;
    library = library.Replace(key, "a.[b]+");
    support = support.Replace(key, "a.[b]+");
    Expect(lookup.Find(90, "a.[b]+", true, true) is { Library.Id: 105, Support.Ids: [106, 107] },
        "library and support names accept the exact literal key");
    library = originalLibrary;
    support = originalSupport;
    recent = support + "1-" + second;
    Expect(lookup.Find(90, key, true, true) is { Library.Run: 80, Support: { Run: 81, Ids: [201] } },
        "newer support keeps the older library without mixing support attempts");
    recent = library;
    Expect(lookup.Find(90, key, true, true) is { Library.Run: 81, Support: { Run: 80, Ids: [106, 107] } },
        "a newer library leaves older support available");
    recent = null;
    Expect(lookup.Check(requested) == requested && lookup.Check(requested with { Id = 101 }) is null &&
        lookup.Check(requested with { Id = 102 }) is null, "explicit producer must own a live artifact");
    Expect(lookup.Find(90, key, true, false) is { Library: not null, Support: null } &&
        lookup.Find(90, key, false, true) is { Library: null, Support: not null },
        "fresh consumer replay and a caller-supplied library disable independent inputs");
    foreach (var other in new[] { ConsumerArtifacts.Key(revision, "lean-b"), ConsumerArtifacts.Key("other", "lean-a") })
        Expect(lookup.Find(90, other, true, true) is { Library: null, Support: null },
            "another verifier or toolchain cannot supply cached inputs");
    producer["workflow_id"] = 5;
    listed = false;
    Expect(lookup.Find(90, key, true, true) is { Library: null, Support: null } && !listed,
        "automatic lookup ignores other workflows");
    foreach (var (property, value) in new[] { ("event", "pull_request"), ("event", "workflow_dispatch"),
        ("head_branch", "patch"), ("conclusion", "failure"), ("status", "in_progress"),
        ("repository", "Other/Project"), ("head_repository", "Fork/Consumer") })
    {
        producer = Run();
        if (property.EndsWith("repository", StringComparison.Ordinal)) producer[property]!["full_name"] = value;
        else producer[property] = value;
        listed = false;
        Expect(lookup.Find(90, key, true, true) is { Library: null, Support: null } &&
            lookup.Check(requested) is null && !listed, "ignore untrusted " + property + " " + value);
    }
}
CheckSources();

static bool HasProblem(JsonNode report, int? catalog, string? group, string message) =>
    report["problems"]!.AsArray().Any(problem =>
        problem!["catalog"]?.GetValue<int>() == catalog && problem["group"]?.GetValue<string>() == group &&
        problem["message"]!.GetValue<string>().Contains(message, StringComparison.Ordinal));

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
    var schedulePath = Path.Combine(plans, "schedule.json");
    var schedule = JsonNode.Parse(File.ReadAllText(schedulePath))!;
    var catalogs = schedule["catalogs"]!.AsArray();
    if (fault == "changed catalog")
    {
        // Even the empty directory fails the CLI check if the catalog and its plan no longer agree.
        catalogs[0]!["plan"]!["manifest"] = new string('a', 64);
        File.WriteAllText(schedulePath, schedule.ToJsonString());
    }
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
        if (index == 0 && fault == "duplicate") rows = [.. rows, rows[0]];
        File.WriteAllText(Path.Combine(directory, "results.json"), JsonSerializer.Serialize(new
        {
            manifest = plan["manifest"], revision = index == 0 && fault == "stale" ? "stale" : revision, rows
        }));
    }
    string output = Path.Combine(work, "merged");
    if (fault == "extra") File.WriteAllText(Path.Combine(downloads, name, "unexpected.json"), "{}");
    if (audit && fault != "missing audit")
    {
        string directory = Directory.CreateDirectory(Path.Combine(downloads, name, "row-0-audit")).FullName;
        File.WriteAllText(Path.Combine(directory, "results.json"), fault switch
        {
            "malformed audit" => """{"count":"one"}""",
            "empty audit" => """{"count":0}""",
            "failed audit" => """{"count":1,"error":"Rejected axiom."}""",
            _ => """{"count":1}"""
        });
    }
    string summary = Path.Combine(work, "summary.md");
    int exit = jobs.Require(Path.Combine(downloads, name), "row-", output, summary, matrix);
    var report = JsonNode.Parse(File.ReadAllText(Path.Combine(output, "results.json")))!;
    var status = fault switch
    {
        "missing" or "swapped" or "duplicate" or "stale" or "changed catalog" => "MISSING",
        "failed" => "failed",
        _ => "rejected"
    };
    Expect((exit == 0) == expected && report["passed"]!.GetValue<bool>() == expected &&
        report["matrixResult"]!.GetValue<string>() == matrix &&
        File.ReadAllText(summary).Contains(status, StringComparison.Ordinal), name);
    var catalog = report["catalogs"]![0]!;
    var problems = catalog["problems"]!.AsArray();
    if (expected)
        Expect(report["problems"]!.AsArray().Count == 0 && problems.Count == 0, name + " has no problems");
    if (matrix != "success")
        Expect(HasProblem(report, null, null, "matrix result") && problems.Count == 0, name + " reason");
    if (fault == "extra")
        Expect(HasProblem(report, null, null, "Unexpected file"), "unexpected file reported");
    if (fault == "failed")
        Expect(problems.Single()!.GetValue<string>().StartsWith("FAILED add/scalar/subtract", StringComparison.Ordinal),
            "CLI failure retained");
    if (fault == "changed catalog")
        Expect(HasProblem(report, 1, null, "merge report") && problems.Count == 0 &&
            report["catalogs"]![1]!["coverage"]!["verified"]!.GetValue<int>() == 1,
            "unavailable CLI report leaves the other catalog intact");
    else if (status == "MISSING")
    {
        var reason = fault switch
        {
            "swapped" => "Wrong manifest", "duplicate" => "Duplicate row",
            "stale" => "Wrong revision", _ => "Missing results"
        };
        Expect(HasProblem(report, 1, "job-1", reason) && catalog["results"]!["rows"]!.AsArray().Count == 0 &&
            problems.Any(problem => problem!.GetValue<string>() == "MISSING add/scalar/subtract"), name + " reason");
        if (fault != "swapped")
            Expect(report["catalogs"]![1]!["coverage"]!["verified"]!.GetValue<int>() == 1,
                name + " keeps the regression catalog");
    }
    if (audit && fault is not null)
    {
        var reason = fault switch
        {
            "malformed audit" => "Malformed", "failed audit" => "Rejected axiom.",
            "empty audit" => "No theorems", _ => "Missing"
        };
        Expect(HasProblem(report, 0, "audit", reason) && problems.Count == 0 &&
            File.Exists(Path.Combine(output, "audit.json")) == (fault is "empty audit" or "failed audit"),
            name + " reason");
    }
    return Path.GetRelativePath(root, Path.Combine(output, "costs"));
}

var previous = Check("single archive", true);
Check("plan again with timings", true, costs: previous);
Check("regression manifest", true, multiple: true);
foreach (var status in new[] { "skipped", "cancelled", "failure", "" })
    Check("matrix " + (status == "" ? "unknown" : status), false, matrix: status);
foreach (var fault in new[] { "missing", "failed", "swapped", "duplicate", "stale", "extra", "changed catalog" })
    Check(fault, false, multiple: true, fault: fault);
foreach (var fault in new[] { "missing audit", "malformed audit", "empty audit", "failed audit" })
    Check(fault, false, audit: true, fault: fault);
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
void CheckComposition(string name, bool passes, string expected, string? excluded = null)
{
    var work = Path.Combine(scratch, name);
    var jobs = new ConsumerJobs(tool, root, work, revision);
    jobs.Plan(Path.GetRelativePath(root, calls), "", 2, "", "", false);
    var plan = JsonNode.Parse(File.ReadAllText(Path.Combine(work, "schedule.json")))!["catalogs"]![0]!["plan"]!;
    var digest = new string('a', 64);
    var input = Path.Combine(work, "downloads");
    string? calleeGroup = null;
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
        var results = JsonSerializer.SerializeToNode(new
        {
            manifest = plan["manifest"], revision = !caller && name == "foreign callee" ? "stale" : revision,
            rows = !caller && name == "duplicate callee" ? new[] { row, row } : [row]
        })!;
        if (!caller)
        {
            calleeGroup = group["id"]!.GetValue<string>();
            var callee = results["rows"]![0]!;
            if (name == "wrong row") callee["id"] = "caller/scalar/production";
            if (name == "missing status") callee.AsObject().Remove("status");
            if (name == "invalid timing") callee["elapsedSeconds"] = -1;
            if (name == "malformed evidence") callee["proves"]!["token"] = "wrong type";
        }
        File.WriteAllText(Path.Combine(directory, "results.json"),
            !caller && name == "truncated callee" ? "{" : results.ToJsonString());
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
    if (excluded is not null)
        Expect(HasProblem(report, 1, calleeGroup, excluded) && costs["rows"]!.AsArray().Count == 1 &&
            catalog["missing"]!.AsArray().Single()!.GetValue<string>() == "callee/scalar/production" &&
            catalog["problems"]!.AsArray().Single()!.GetValue<string>() == "MISSING callee/scalar/production",
            name + " excluded from composition");
    else if (!passes)
        Expect(costs["rows"]![1]!["status"]!.GetValue<string>() == "failed" &&
            catalog["problems"]!.AsArray().Single()!.GetValue<string>().StartsWith("FAILED ", StringComparison.Ordinal),
            "failed callee stays in the results");
}
CheckComposition("split", true, "verified-composed");
CheckComposition("different closure", true, "verified-assuming");
CheckComposition("failed callee", false, "verified-assuming");
foreach (var (name, reason) in new[]
{
    ("foreign callee", "Wrong revision"), ("duplicate callee", "Duplicate row"),
    ("wrong row", "Rows do not match"), ("truncated callee", "Malformed results"),
    ("missing status", "Malformed results"), ("invalid timing", "Malformed row"),
    ("malformed evidence", "CLI could not read")
})
    CheckComposition(name, false, "verified-assuming", reason);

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

sealed class MetadataHandler : HttpMessageHandler
{
    internal int Count { get; private set; }
    internal System.Net.HttpStatusCode Status { get; set; } = System.Net.HttpStatusCode.OK;

    protected override HttpResponseMessage Send(HttpRequestMessage request, CancellationToken cancellationToken)
    {
        Count++;
        if (request.RequestUri?.Host != "api.github.com" || request.RequestUri.Scheme != "https" ||
            request.RequestUri.AbsolutePath != "/repos/owner/consumer/actions/runs/123" ||
            request.Headers.Authorization?.ToString() != "Bearer fixture" || request.Headers.UserAgent.Count == 0)
            throw new InvalidOperationException("Wrong Actions request.");
        return new(Status)
        {
            Content = new StringContent(Status == System.Net.HttpStatusCode.OK ? "{\"id\":123}" : "fixture")
        };
    }

    protected override Task<HttpResponseMessage> SendAsync(HttpRequestMessage request, CancellationToken token) =>
        throw new NotSupportedException();
}
