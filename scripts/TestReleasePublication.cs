#!/usr/bin/env dotnet
#:property PublishAot=false
#:include Verification/Verification.cs
#:include Checking/DeepChecks.cs
#:include Checking/FailureReports.cs
#:include Checking/LeanDiagnostics.cs
#:include Checking/BindingImage.cs
#:include Checking/DeepCheckInputs.cs
#:include CI/ReleasePublication.cs
#:include CI/PublishedRelease.cs

using System.IO.Compression;
using System.Net;
using System.Text;
using System.Text.Json;
using System.Xml.Linq;

var key = new string('b', 64);
var commit = new string('c', 40);
var pin = File.ReadAllText(At("lean-toolchain")).Trim();
var main = ReleasePlan.For(key, "refs/heads/main", "push", null);
var tag = ReleasePlan.For(key, "refs/tags/v1.2.3", "push", "ignored");
var manual = ReleasePlan.For(key, "refs/heads/main", "workflow_dispatch", "");
var checks = 0;
void Check(bool valid, string error)
{
    if (!valid) throw new Exception(error);
    checks++;
}

void Reject(Action operation)
{
    try { operation(); }
    catch (InvalidDataException) { checks++; return; }
    throw new Exception("Accepted invalid release input");
}

Check(main.Publish && main.MainPush && main.Tag == MainReleaseTag(key) &&
    main.Version == "0.1.0-main.bbbbbbbbbbbb" && main.Outputs(false).Contains("publish-needed=false"), "Main plan");
Check(tag.Publish && !tag.MainPush && tag.Tag == "v1.2.3" && tag.Version == "1.2.3" &&
    tag.Outputs(true).Contains("prerelease=false"), "Tag plan");
Check(!manual.Publish && manual.Tag == "v0.0.0-manual" && manual.Version == "0.0.0-manual", "Manual plan");
var custom = ReleasePlan.For(key, "refs/heads/feature", "workflow_dispatch", "v0.1.2-try");
Check(!custom.Publish && custom.Version == "0.1.2-try", "Custom manual plan");
foreach (var invalid in new[] { "v", "v1\npublish-needed=true", "v1;Property=bad", "../ref" })
    Reject(() => ReleasePlan.For(key, "refs/heads/main", "workflow_dispatch", invalid));
Reject(() => ReleasePlan.For("bad", "refs/heads/main", "push", null));

static HttpResponseMessage Data(object value) => new(HttpStatusCode.OK) { Content = JsonContent.Create(value) };

var workflow = File.ReadAllText(".github/workflows/release-library.yml").ReplaceLineEndings("\n");
Check(workflow.Contains("pattern: certified-library-release-*-*") &&
    workflow.Contains("name: certified-library-release-bundle") &&
    workflow.Contains("name: certified-library-release-${{ matrix.rid }}"), "Bundle matches runtime download");
const string mainPush = "github.ref == 'refs/heads/main' && github.event_name == 'push'";
Check(workflow.Contains("startsWith(github.ref, 'refs/tags/v') ||") &&
    workflow.Contains($"({mainPush})") &&
    !workflow.Contains("pull_request"), "Unexpected release trigger");
Check(workflow.Contains("\n  group: release-library-${{ github.ref }}" +
    "${{ github.ref_type == 'branch' && github.event_name == 'workflow_dispatch' && '-manual' || '' }}\n"),
    "Manual branch validation must run separately from publication on the same ref");
Check(workflow.Contains("\n  cancel-in-progress: ${{ " + mainPush + " && github.run_attempt == '1' }}\n"),
    "Only a new push to main may cancel a running release");

var packageName = $"Nethermind.LeanCIL.{main.Version}.nupkg";
var archiveKey = new string('c', 64);
string[] inventory = [packageName, .. ReleaseRuntimes.Select(ReleaseDescriptorName),
    .. ReleaseRuntimes.Select(runtime => ReleaseAssetName(runtime, archiveKey))];

async Task CheckPlanning(bool complete, string? missing = null, string? unfinished = null, string? extra = null)
{
    var names = inventory.Where(name => name != missing).ToList();
    if (extra != null) names.Add(extra);
    int calls = 0;
    using var api = new GitHubReleases("owner/repo", "test", new ReleaseServer(request =>
    {
        calls++;
        var path = request.RequestUri!.PathAndQuery;
        Check(request.Method == HttpMethod.Get, "Write during planning");
        if (path == "/repos/owner/repo/releases/tags/" + main.Tag)
            return Data(new { id = 42, tag_name = main.Tag, draft = false });
        if (path == "/repos/owner/repo/releases/42/assets?per_page=100&page=1")
            return Data(Enumerable.Range(1, 100).Select(id => new { id, name = "item" + id, state = "uploaded" }));
        Check(path == "/repos/owner/repo/releases/42/assets?per_page=100&page=2", "Release pagination");
        return Data(names.Select((name, index) => new
        {
            id = 101 + index, name, state = name == unfinished ? "starter" : "uploaded"
        }));
    }));
    Check(await api.Complete(main) == complete && calls == 3,
        $"Wrong completeness or page count for {missing}, {unfinished}, {extra}");
}

await CheckPlanning(true, extra: "notes.md");
foreach (var name in inventory)
{
    await CheckPlanning(false, missing: name);
    await CheckPlanning(false, unfinished: name);
}
await CheckPlanning(false, missing: packageName, extra: "Nethermind.LeanCIL.1.2.3.nupkg");
var linux = ReleaseAssetName("linux-x64", archiveKey);
foreach (var invalid in new[] { linux + ".tmp", "old-" + linux, ReleaseAssetName("linux-arm64", archiveKey),
    ReleaseAssetName("linux-x64", archiveKey[..^1]), ReleaseAssetName("linux-x64", archiveKey + "a"),
    ReleaseAssetName("linux-x64", new string('z', 64)), ReleaseAssetName("linux-x64", archiveKey.ToUpperInvariant()) })
    await CheckPlanning(false, missing: linux, extra: invalid);
using (var absent = new GitHubReleases("owner/repo", "test", new ReleaseServer(_ => new(HttpStatusCode.NotFound))))
    Check(!await absent.Complete(main), "Skipped a missing release");
using (var failed = new GitHubReleases("owner/repo", "test", new ReleaseServer(_ => new(HttpStatusCode.Forbidden))))
{
    try { await failed.Complete(main); throw new Exception("Ignored GitHub error"); }
    catch (HttpRequestException) { checks++; }
}
using (var unused = new GitHubReleases("owner/repo", "test", new ReleaseServer(_ => throw new Exception("Unexpected"))))
{
    try { await unused.Publish(manual, commit, []); throw new Exception("Manual release"); }
    catch (InvalidDataException) { checks++; }
    try { await unused.Publish(main, commit, []); throw new Exception("Missing planned package"); }
    catch (InvalidDataException) { checks++; }
}

async Task CheckPublication(ReleasePlan plan, FileInfo[] files, bool existing = false, bool broken = false)
{
    int uploaded = 0, deleted = 0, drafts = 0, published = 0;
    var expected = files.ToList();
    if (existing && plan.MainPush)
    {
        // Only the last descriptor survived. Repair it before supplying either missing descriptor.
        expected.Remove(files[^1]);
        expected.Insert(expected.FindIndex(file => file.Extension == ".json"), files[^1]);
    }
    using var api = new GitHubReleases("owner/repo", "test", new ReleaseServer(request =>
    {
        var uri = request.RequestUri!;
        var method = request.Method;
        var path = uri.PathAndQuery;
        var release = new { id = 42, tag_name = plan.Tag, draft = false };
        if (method == HttpMethod.Get && path == "/repos/owner/repo/releases/tags/" + plan.Tag)
            return existing ? Data(release) : new HttpResponseMessage(HttpStatusCode.NotFound);
        if (method == HttpMethod.Get && path == "/repos/owner/repo/releases?per_page=100&page=1")
            return Data(Array.Empty<object>());
        if (method == HttpMethod.Get && path == "/repos/owner/repo/releases/42/assets?per_page=100&page=1")
            return !existing ? Data(Array.Empty<object>()) : Data(new[]
            {
                new { id = 1, name = "keep.md", state = "uploaded" },
                new { id = 2, name = plan.MainPush ? files[^1].Name : files[0].Name, state = "uploaded" }
            });
        if (method == HttpMethod.Delete && path == "/repos/owner/repo/releases/assets/2")
        {
            deleted++;
            return new HttpResponseMessage(HttpStatusCode.NoContent);
        }
        if (method == HttpMethod.Post && path == "/repos/owner/repo/releases")
        {
            var body = request.Content!.ReadFromJsonAsync<JsonElement>().GetAwaiter().GetResult();
            Check(body.GetProperty("tag_name").GetString() == plan.Tag && body.GetProperty("draft").GetBoolean(),
                "Wrong draft tag");
            if (plan.MainPush)
                Check(body.GetProperty("target_commitish").GetString() == commit &&
                    body.GetProperty("prerelease").GetBoolean() &&
                    body.GetProperty("body").GetString()!.Contains(key), "Main release target");
            else Check(body.GetProperty("generate_release_notes").GetBoolean(), "Missing release notes");
            drafts++;
            return Data(new { id = 42, tag_name = plan.Tag, draft = true });
        }
        if (method == HttpMethod.Patch && path == "/repos/owner/repo/releases/42")
        {
            var body = request.Content!.ReadFromJsonAsync<JsonElement>().GetAwaiter().GetResult();
            Check(!body.GetProperty("draft").GetBoolean() && uploaded == files.Length, "Published before all uploads");
            published++;
            return Data(release);
        }
        var file = expected[uploaded++];
        Check(method == HttpMethod.Post && uri.Host == "uploads.github.com" &&
            path == "/repos/owner/repo/releases/42/assets?name=" + file.Name, "Wrong upload path");
        var content = request.Content!.ReadAsByteArrayAsync().GetAwaiter().GetResult();
        Check(content.SequenceEqual(File.ReadAllBytes(file.FullName)), "Uploaded different bytes");
        return Data(new { name = file.Name, state = "uploaded", size = broken ? 0 : content.Length });
    }));
    try { await api.Publish(plan, commit, files); }
    catch (InvalidDataException) when (broken && uploaded == 1 && published == 0) { checks++; return; }
    Check(!broken && uploaded == 7 && drafts == (existing ? 0 : 1) && deleted == (existing ? 1 : 0) &&
        published == drafts, "Wrong release operations");
}

async Task Recovery(ReleasePlan plan, FileInfo[] files, bool maintainer)
{
    const string releases = "/repos/owner/repo/releases";
    var nextCommit = new string('d', 40);
    bool failedLookup = false, lostLookup = false;
    string? interruptReplacement = null;
    var creator = maintainer ? "maintainer" : "github-actions[bot]";
    string? notes = maintainer ? plan.Marker + " edited" : null;
    var saved = new Dictionary<string, (int Id, string? Digest)>();
    int drafts = 0, published = 0, deleted = 0;
    int[] attempts = new int[files.Length];
    using var api = new GitHubReleases("owner/repo", "test", new ReleaseServer(request =>
    {
        var path = request.RequestUri!.PathAndQuery;
        if (path == releases + "/tags/" + plan.Tag)
            return published == 0 ? new HttpResponseMessage(HttpStatusCode.NotFound) :
                Data(new { id = 42, tag_name = plan.Tag, draft = false });
        if (path == releases + "?per_page=100&page=1")
            return Data(Enumerable.Range(1, 100).Select(i => new { tag_name = plan.Tag + "-" + i }));
        if (path == releases + "?per_page=100&page=2")
            return notes == null ? Data(Array.Empty<object>()) : Data(new[]
            {
                new { id = 42, tag_name = plan.Tag, draft = true, body = notes, author = new { login = creator } }
            });
        if (request.Method == HttpMethod.Post && path == releases)
        {
            drafts++;
            notes = request.Content!.ReadFromJsonAsync<JsonElement>().GetAwaiter().GetResult()
                .GetProperty("body").GetString();
            return Data(new { id = 42, tag_name = plan.Tag, draft = true });
        }
        if (path == releases + "/42/assets?per_page=100&page=1" && attempts[2] == 1 && !maintainer && !failedLookup)
        {
            failedLookup = true;
            return new HttpResponseMessage(HttpStatusCode.ServiceUnavailable);
        }
        if (path == releases + "/42/assets?per_page=100&page=1" && attempts[3] == 1 && !maintainer && !lostLookup)
        {
            lostLookup = true;
            return new HttpResponseMessage(HttpStatusCode.OK) { Content = new InterruptedListing() };
        }
        if (path == releases + "/42/assets?per_page=100&page=1")
            return Data(saved.Select(pair => new { name = pair.Key, id = pair.Value.Id, digest = pair.Value.Digest,
                state = pair.Value.Digest == null ? "starter" : "uploaded" }));
        if (request.Method == HttpMethod.Patch && path == releases + "/42")
        {
            var patch = request.Content!.ReadFromJsonAsync<JsonElement>().GetAwaiter().GetResult();
            Check(patch.GetProperty("target_commitish").GetString() == nextCommit &&
                patch.GetProperty("body").GetString()!.Contains(nextCommit), "Stale main draft commit");
            Check(saved.Count == files.Length && saved.Values.All(item => item.Digest != null), "Incomplete draft");
            published++;
            return Data(new { id = 42, tag_name = plan.Tag, draft = false });
        }
        if (request.Method == HttpMethod.Delete)
        {
            var name = saved.Single(pair => path == releases + "/assets/" + pair.Value.Id).Key;
            if (name == interruptReplacement)
            {
                interruptReplacement = null;
                return new HttpResponseMessage(HttpStatusCode.Forbidden);
            }
            Check(saved.Remove(name), "No upload to replace");
            deleted++;
            return new HttpResponseMessage(HttpStatusCode.NoContent);
        }
        int index = Array.FindIndex(files, file => path == releases + "/42/assets?name=" + file.Name);
        Check(index >= 0 && request.Method == HttpMethod.Post, "Unexpected draft request");
        var file = files[index];
        var bytes = request.Content!.ReadAsByteArrayAsync().GetAwaiter().GetResult();
        Check(bytes.SequenceEqual(File.ReadAllBytes(file.FullName)), "Upload stream was not rewound");
        if (++attempts[index] == 1 && !maintainer)
        {
            if (index == 1) return new HttpResponseMessage(HttpStatusCode.Forbidden);
            if (index == 2)
            {
                saved.Add(file.Name, (3, null));
                return new HttpResponseMessage(HttpStatusCode.BadGateway);
            }
        }
        saved.Add(file.Name, (index + 1, "sha256:" + Sha(file.FullName)));
        if (index == 3 && !maintainer && attempts[index] == 1)
            throw new HttpRequestException("Connection reset after upload");
        return Data(new { name = file.Name, state = "uploaded", size = bytes.Length });
    }));
    if (!maintainer)
    {
        try { await api.Publish(plan, commit, files); throw new Exception("Ignored a permanent upload failure"); }
        catch (HttpRequestException error) when (error.StatusCode == HttpStatusCode.Forbidden) { checks++; }
        Check(saved.Count == 1 && published == 0 && drafts == 1, "Failed upload changed publication state");
    }
    await api.Publish(plan, nextCommit, files);
    Check(saved.Count == files.Length && drafts == (maintainer ? 0 : 1) && published == drafts && deleted == drafts,
        "Draft was duplicated, abandoned or published without permission");
    if (maintainer) return;
    Check(failedLookup && lostLookup && attempts.SequenceEqual([1, 2, 2, 1, 1, 1, 1]), "Wrong files retried");
    // The earlier build has different archive bytes. Its stale plan must not replace the published files.
    saved[files[0].Name] = (1, "sha256:" + new string('e', 64));
    await api.Publish(plan, commit, files);
    Check(published == 1 && drafts == 1 && deleted == 1, "An earlier rerun changed a complete main release");

    // A failed replacement must leave the original gap visible to the next push.
    var descriptor = files[^1];
    foreach (var gap in new[] { files[0], files.Single(file => file.Name == packageName) })
    {
        if (gap.Name == packageName) saved.Remove(gap.Name);
        else saved[gap.Name] = (saved[gap.Name].Id, null);
        saved[descriptor.Name] = (saved[descriptor.Name].Id, "sha256:" + new string('e', 64));
        interruptReplacement = descriptor.Name;
        try { await api.Publish(plan, commit, files); throw new Exception("Skipped incomplete release"); }
        catch (HttpRequestException error) when (error.StatusCode == HttpStatusCode.Forbidden) { checks++; }
        Check(!await api.Complete(plan), "Interrupted repair looks complete");
        await api.Publish(plan, commit, files);
        Check(await api.Complete(plan) && saved[descriptor.Name].Digest == "sha256:" + Sha(descriptor.FullName) &&
            saved[gap.Name].Digest == "sha256:" + Sha(gap.FullName), "Incomplete release was not repaired");
    }
}

async Task ChangedTag()
{
    using var api = new GitHubReleases("owner/repo", "test", new ReleaseServer(request =>
    {
        if (request.RequestUri!.AbsolutePath.EndsWith("/tags/" + tag.Tag)) return new(HttpStatusCode.NotFound);
        Check(request.Method == HttpMethod.Get && request.RequestUri.AbsolutePath.EndsWith("/releases"),
            "Touched a draft for a different key");
        return Data(new[]
        {
            new { id = 42, tag_name = tag.Tag, draft = true, body = ReleasePlan.MarkerPrefix + "old -->",
                author = new { login = "github-actions[bot]" } }
        });
    }));
    try { await api.Publish(tag, commit, []); throw new Exception("Accepted stale tag draft"); }
    catch (InvalidDataException error) when (error.Message.Contains("different library source key")) { checks++; }
}

static void WriteTool(string path, (string Name, byte[] Bytes)[] entries)
{
    using var output = File.Create(path);
    using var package = new ZipArchive(output, ZipArchiveMode.Create);
    foreach (var (name, bytes) in entries)
    {
        using var entry = package.CreateEntry(name).Open();
        entry.Write(bytes);
    }
}

ReleaseProvenance Producer(ReleasePlan plan)
{
    var owner = plan.Publish ? "NethermindEth" : "fork";
    var workflowPath = owner + "/LeanCIL/.github/workflows/release-library.yml@";
    var reference = plan.Publish && !plan.MainPush ? "refs/tags/" + plan.Tag : "refs/heads/main";
    return new(commit, plan.Source, pin, workflowPath + reference, commit, "1234567",
        plan.Publish ? "push" : "workflow_dispatch");
}

static (string Name, byte[] Bytes) Specification(string version, string? revision, string id = PackageId)
{
    var repository = revision == null ? "" : $"<repository type=\"git\" commit=\"{revision}\" />";
    return ("Nethermind.LeanCIL.nuspec", Encoding.UTF8.GetBytes($"""
        <package xmlns="urn:fixture"><metadata>
          <id>{id}</id><version>{version}</version>{repository}
        </metadata></package>
        """));
}

FileInfo[] CheckTool(ReleasePlan plan, string assets, string packages)
{
    const string root = "tools/net11.0/any/";
    var command = (root + "Nethermind.LeanCIL.dll", Array.Empty<byte>());
    var pins = ReleaseRuntimes.Select(ReleaseDescriptorName).Select(name =>
        (Name: root + "verification/" + name, Bytes: File.ReadAllBytes(Path.Combine(assets, name)))).ToArray();
    var libraries = plan.CheckLibraries(assets, Producer(plan));
    var spec = Specification(plan.Version, commit);
    var toolchain = (Name: root + "verification/lean-toolchain", Bytes: Encoding.UTF8.GetBytes(pin + "\r\n"));
    var tool = Path.Combine(packages, $"Nethermind.LeanCIL.{plan.Version}.nupkg");
    void RejectTool((string Name, byte[] Bytes)[] entries)
    {
        WriteTool(tool, entries);
        Reject(() => libraries.WithTool(packages));
    }

    File.WriteAllText(tool, "tool");
    Reject(() => libraries.WithTool(packages));
    var first = pins[0];
    var rest = pins[1..];
    var changed = first.Bytes.ToArray();
    changed[0] ^= 1;
    RejectTool([spec, toolchain, .. pins]);
    RejectTool([command, spec, .. pins]);
    RejectTool([command, spec, (toolchain.Name, "other"u8.ToArray()), .. pins]);
    RejectTool([command, toolchain, .. pins]);
    RejectTool([command, toolchain, Specification("9.9.9", commit), .. pins]);
    RejectTool([command, toolchain, Specification(plan.Version, commit, "Other"), .. pins]);
    RejectTool([command, toolchain, Specification(plan.Version, null), .. pins]);
    var alias = (toolchain.Name.Replace('/', '\\'), toolchain.Bytes);
    RejectTool([command, spec, alias, .. pins]);
    RejectTool([command, spec, alias, toolchain, .. pins]);
    var xml = Encoding.UTF8.GetString(spec.Bytes);
    void RejectMetadata(string text) =>
        RejectTool([command, toolchain, (spec.Name, Encoding.UTF8.GetBytes(text)), .. pins]);
    RejectMetadata(xml.Replace("package", "document"));
    foreach (var field in new[] { "id", "version", "repository" })
        RejectMetadata(xml.Replace("</metadata>", $"<{field}>duplicate</{field}></metadata>"));
    RejectTool([command, toolchain, Specification(plan.Version, new string('d', 40)), .. pins]);
    var contents = new[] { command, spec, toolchain };
    RejectTool([.. contents, command, .. pins]);
    RejectTool([.. contents, toolchain, .. pins]);
    RejectTool([.. contents, spec, .. pins]);
    RejectTool([.. contents, .. rest]);
    RejectTool([.. contents, .. pins, first]);
    RejectTool([.. contents, .. pins, (first.Name.ToUpperInvariant(), first.Bytes)]);
    RejectTool([.. contents, .. pins, (root + "verification/" + ReleaseDescriptorName("linux-arm64"), first.Bytes)]);
    RejectTool([.. contents, (root + ReleaseDescriptorName(ReleaseRuntimes[0]), first.Bytes), .. rest]);
    RejectTool([.. contents, (first.Name, changed), .. rest]);
    RejectTool([.. contents, (first.Name, [.. first.Bytes, (byte)'\n']), .. rest]);
    WriteTool(tool, [.. contents, .. pins]);
    var otherName = Path.Combine(packages, "Nethermind.LeanCIL.9.9.9.nupkg");
    File.Move(tool, otherName);
    Reject(() => libraries.WithTool(packages));
    File.Move(otherName, tool);
    var files = libraries.WithTool(packages);
    Check(files.Length == 2 * pins.Length + 1 && files[pins.Length].FullName == tool &&
        files.TakeLast(pins.Length).All(file => file.Extension == ".json"), "Descriptor order");
    return files;
}

// Simulate the download and every child command without installing the tool or invoking Lean.
async Task CheckFirstUse(ReleasePlan plan, string directory, string fault = "", int expectedCalls = 4,
    bool legacy = false)
{
    const string root = "tools/net11.0/any/";
    var runtime = System.Runtime.InteropServices.RuntimeInformation.RuntimeIdentifier;
    var manifest = Path.Combine(directory, "cache-manifest.json");
    File.WriteAllText(manifest, "fixture manifest");
    var version = fault == "version" ? "2.0.0" : plan.Version;
    var revision = legacy || fault == "missing commit" ? null : fault == "commit" ? new string('d', 40) : commit;
    var producer = Producer(plan);
    if (fault == "fork")
        producer = producer with { WorkflowRef = producer.WorkflowRef.Replace("NethermindEth", "fork") };
    if (fault == "missing source key") producer = producer with { SourceKey = null! };
    if (fault is "descriptor toolchain" or "checkout toolchain") producer = producer with { LeanToolchain = "other" };
    if (fault == "manual bundle")
        producer = producer with { WorkflowRef = Producer(main).WorkflowRef, EventName = "workflow_dispatch" };
    var libraryKey = new string('a', 64);
    var schema = legacy || fault == "mixed schema" ? 1 : fault == "unknown schema" ? 3 : 2;
    var asset = new CertifiedReleaseAsset(schema, fault == "tag" ? "v2.0.0" : plan.Tag, runtime, libraryKey,
        ReleaseAssetName(runtime, libraryKey), 900, archiveKey, Sha(manifest))
    {
        Provenance = legacy || fault == "missing producer" ? null : producer
    };
    var tool = Path.Combine(directory, "tool.nupkg");
    var packagedPin = fault is "toolchain" or "checkout toolchain" ? "other" : pin + "\r\n";
    WriteTool(tool,
    [
        Specification(version, revision),
        (root + "Nethermind.LeanCIL.dll", []),
        (root + "verification/lean-toolchain", Encoding.UTF8.GetBytes(packagedPin)),
        (root + "verification/" + ReleaseDescriptorName(runtime), JsonSerializer.SerializeToUtf8Bytes(asset, Json))
    ]);
    var bytes = File.ReadAllBytes(tool);
    Task<byte[]> Download(Uri uri)
    {
        Check(uri.AbsoluteUri == "https://github.com/NethermindEth/LeanCIL/releases/download/" +
            plan.Tag + "/" + plan.PackageName, "Unexpected first-use download");
        return Task.FromResult(bytes);
    }
    string? cli = null, assembly = null, cache = null;
    var calls = 0;
    var traces = new HashSet<string>();
    var fallbackCaches = new HashSet<string>();
    string? lastCache = null;
    string ExecuteProbe(System.Diagnostics.ProcessStartInfo start, int call)
    {
        var args = start.ArgumentList;
        var env = start.Environment;
        var probeCache = env["LEANCIL_CACHE_DIR"]!;
        var trace = env["LEANCIL_TRACE_DIRECTORY"]!;
        env.TryGetValue("LEANCIL_CERTIFIED_LIBRARY_DESCRIPTOR", out var descriptor);
        var certificate = Path.Combine(args[1], "verified.json");
        var check = call switch { 5 => "fresh", 6 => "rebuild", 7 => "missing", 9 => "incompatible",
            11 => "digest", 8 or 10 or 12 => "reuse", _ => throw new Exception("Unexpected probe") };
        Check(start.FileName == cli && start.RedirectStandardError &&
            args is ["verify", _, "--proof", _, ..] && !File.Exists(certificate) && traces.Add(trace),
            "Expected an independent Add verification");
        var warm = check is "fresh" or "reuse";
        var build = warm ? "cache" : check == "rebuild" ? "fresh" : "closure";
        var messages = "";
        if (check is "fresh" or "rebuild")
            Check(probeCache == cache && descriptor is null, "Expected the populated download cache");
        else if (warm)
            Check(probeCache == lastCache && descriptor is null, "Expected the completed source cache");
        else
        {
            Check(descriptor is not null && probeCache != cache && fallbackCaches.Add(probeCache) &&
                !Directory.EnumerateFileSystemEntries(probeCache).Any(), "Expected a cold fallback cache");
            lastCache = probeCache;
            var candidate = File.Exists(descriptor)
                ? JsonSerializer.Deserialize<CertifiedReleaseAsset>(File.ReadAllBytes(descriptor)) : null;
            const string fallback = "Certified library download unavailable; building from sources. ";
            switch (check)
            {
                case "missing":
                    Check(candidate is { Schema: 1, Provenance: null } && candidate.Tag != asset.Tag &&
                        ValidReleaseAsset(candidate, libraryKey), "Expected a local pin to a missing tag");
                    messages = "Downloading certified Lean verification library\n" + fallback +
                        "Response status code does not indicate success: 404 (Not Found).";
                    break;
                case "incompatible":
                    Check(candidate is not null && candidate.Runtime != runtime &&
                        ValidReleaseAsset(candidate, libraryKey, candidate.Runtime), "Expected another runtime");
                    messages = fallback + "Certified library descriptor does not match the runtime";
                    break;
                case "digest":
                    Check(candidate is not null && candidate.ArchiveSha256 != asset.ArchiveSha256 &&
                        candidate with { ArchiveSha256 = asset.ArchiveSha256 } == asset, "Expected a digest mismatch");
                    messages = "Downloading certified Lean verification library\n" + fallback +
                        (fault == "network" ? "Timeout" : "Release archive identity or integrity mismatch");
                    break;
            }
        }
        Check(warm ? args is [_, _, _, _, "--fresh"] :
            check == "rebuild" ? args is [_, _, _, _, "--rebuild-library"] : args.Count == 4, "Probe options");
        if (check == "incompatible") build = "fresh";
        if (check == "digest")
            messages += "\n" + (fault == "second timeout" ? "Certified library download unavailable; " +
                "building from sources. Timeout" : messages);
        if (fault == "download" && check == "rebuild") messages = "Downloading certified Lean verification library";
        if (fault == "warm fallback")
            messages = "Certified library download unavailable; building from sources. Timeout";
        if (fault == "no request" && check == "missing") messages = messages.Split('\n')[1];
        if (fault == "wrong status" && check == "missing") messages = messages.Replace("404", "403");
        if (fault == "ignored pin" && check == "missing") build = "release";
        if (fault == "early request" && check == "incompatible")
            messages = "Downloading certified Lean verification library\n" + messages;
        if (fault == "stale" && check == "fresh") return messages;
        if (fault == "no reuse" && check == "reuse") build = "fresh";
        if (fault == "no rebuild" && check == "rebuild") build = "cache";
        string[]? modules = build == "closure" ? ["CIL"] : null;
        if (fault == "no modules" && check == "missing") modules = [];
        var entry = modules is null || fault == "wrong closure" ? libraryKey : ClosureKey(libraryKey, modules);
        var report = new Report(CertificateSchema, Sha(assembly!), Sha(Path.Combine(args[1], "identity.json")),
            "ExampleProof.correctness", [], "audit", new() { ["proof:" + args[3]] = Sha(args[3]) },
            BindingSection.Default, entry, build, "extraction", libraryModules: modules);
        File.WriteAllText(certificate, JsonSerializer.Serialize(report));
        List<string> stages = ["Checking Proof: Add"];
        if (fault == "proof hit") stages.Clear();
        if (!warm)
        {
            var what = modules is null ? "fresh Lean verification library" : "the framework modules the proof imports";
            stages.Add("Building " + what);
            var replay = modules is null ? "Kernel replay of " : "Joint kernel replay of ";
            if (fault != "no replay") stages.Add(replay + what);
        }
        File.WriteAllLines(Path.Combine(trace, "trace.jsonl"),
            stages.Select(stage => JsonSerializer.Serialize(new { stage, exitCode = 0 })));
        return messages;
    }

    string ExecuteFirstUse(System.Diagnostics.ProcessStartInfo start)
    {
        var args = start.ArgumentList;
        var env = start.Environment;
        if (calls >= 4) return ExecuteProbe(start, ++calls);
        var localCache = env["LEANCIL_CACHE_DIR"]!;
        cache ??= localCache;
        var workingDirectory = start.FileName == "dotnet" ? Root : Path.GetDirectoryName(cache);
        Check(start.WorkingDirectory == workingDirectory, "Wrong working directory for " + args[0]);
        Check(!start.UseShellExecute && cache == localCache && env["ELAN_TOOLCHAIN"] == pin &&
            !env.ContainsKey("LEANCIL_CERTIFIED_LIBRARY") && !env.ContainsKey("LEANCIL_CERTIFIED_LIBRARY_DESCRIPTOR"),
            "Unexpected inherited input");
        switch (++calls)
        {
            case 1:
                Check(start.FileName == "dotnet" && args is ["tool", "install", "Nethermind.LeanCIL",
                    "--version", _, "--tool-path", _, "--configfile", _] && args[4] == plan.Version,
                    "Unexpected tool install");
                var sources = XElement.Load(args[8]).Element("packageSources")!;
                var feed = (string)sources.Elements("add").Single().Attribute("value")!;
                Check(sources.Elements().First().Name == "clear" &&
                    File.ReadAllBytes(Directory.GetFiles(feed).Single()).SequenceEqual(bytes) &&
                    !Directory.Exists(env["NUGET_PACKAGES"]) && !Directory.Exists(args[6]),
                    "Install must use the pinned package in an isolated feed");
                cli = Path.Combine(args[6], OperatingSystem.IsWindows() ? "leancil.exe" : "leancil");
                break;
            case 2:
                Check(start.FileName == "dotnet" && args[0] == "build" && args[1] == At("Examples/Assembly"),
                    "Expected the example assembly");
                var output = Directory.CreateDirectory(args[args.IndexOf("--output") + 1]);
                assembly = Path.Combine(output.FullName, "Examples.dll");
                File.WriteAllText(assembly, "example");
                break;
            case 3:
                Check(start.FileName == cli && args is ["extract", _, "Arithmetic::Add(ulong,ulong)", _] &&
                    args[1] == assembly, "Expected the installed extractor");
                Directory.CreateDirectory(args[3]);
                File.WriteAllText(Path.Combine(args[3], "identity.json"), "identity");
                if (fault == "populated") File.WriteAllText(Path.Combine(cache, "other"), "existing library");
                break;
            case 4:
                Check(start.FileName == cli && args is ["verify", _, "--proof", _] &&
                    args[3] == Path.Combine(start.WorkingDirectory, "Add.lean") &&
                    Sha(args[3]) == Sha(At("Examples/Proofs/Add.lean")) &&
                    !Directory.EnumerateFileSystemEntries(cache).Any(), "Expected a first verification");
                var library = Directory.CreateDirectory(Path.Combine(cache, libraryKey)).FullName;
                var installed = Path.Combine(library, "cache-manifest.json");
                File.Copy(manifest, installed);
                if (fault == "manifest") File.AppendAllText(installed, "changed");
                var report = new Report(CertificateSchema, Sha(assembly!), Sha(Path.Combine(args[1], "identity.json")),
                    fault == "theorem" ? "Other" : "ExampleProof.correctness", [], "audit",
                    new() { ["proof:" + args[3]] = Sha(args[3]) }, BindingSection.Default, libraryKey,
                    fault == "fallback" ? "fresh" : "release", "extraction");
                report = fault switch
                {
                    "assembly" => report with { assemblySha256 = archiveKey },
                    "identity" => report with { identitySha256 = archiveKey },
                    "proof" => report with { inputs = new() { ["proof:" + args[3]] = archiveKey } },
                    "library key" => report with { libraryKey = archiveKey },
                    _ => report
                };
                File.WriteAllText(Path.Combine(args[1], "verified.json"), JsonSerializer.Serialize(report));
                Check(traces.Add(env["LEANCIL_TRACE_DIRECTORY"]!), "Expected a separate first-use trace");
                File.WriteAllLines(Path.Combine(env["LEANCIL_TRACE_DIRECTORY"]!, "trace.jsonl"),
                [
                    JsonSerializer.Serialize(new { stage = "Opening certified Lean verification library",
                        durationSeconds = 12, exitCode = 0 }),
                    JsonSerializer.Serialize(new { stage = "Joint kernel replay of reused Lean verification library",
                        durationSeconds = 3, exitCode = fault == "replay" ? 1 : 0 })
                ]);
                break;
            default: throw new Exception("Unexpected first-use command");
        }
        return "";
    }
    try
    {
        var result = await PublishedRelease.Check(plan.Tag, fault == "digest" ? key : Sha(tool), Download,
            ExecuteFirstUse, checkFallbacks: expectedCalls > 4);
        Check(expectedCalls > 4
            ? result.followUps?.Select(row => (row.check, row.libraryBuild)).SequenceEqual(
                [("fresh", "cache"), ("rebuild", "fresh"), ("missing", "closure"), ("incompatible", "fresh"),
                    ("digest", "closure")]) == true
            : result.followUps is null &&
                !JsonSerializer.Serialize(result).Contains("followUps", StringComparison.Ordinal),
            "Unexpected follow-up measurements");
        Check(fault == "" && calls == expectedCalls && result.packageBytes == bytes.Length &&
            result.archiveBytes == 900 && result.libraryReplaySeconds == 3 && result.libraryOpenSeconds == 12,
            "Wrong first-use result for " + fault);
    }
    catch (InvalidDataException) when (fault != "" && calls == expectedCalls) { checks++; }
    Check(!Directory.Exists(cache) && !fallbackCaches.Any(Directory.Exists), "First-use workspace retained");
}

await ChangedTag();
var scratch = Directory.CreateTempSubdirectory("LeanCIL release ");
try
{
    foreach (var (ci, actions) in new[] { ("true", ""), ("", "TRUE") })
    {
        try { PublishedRelease.RequireLocal(ci, actions); throw new Exception("Ignored CI source-only policy"); }
        catch (InvalidOperationException) { checks++; }
    }
    Dictionary<string, string?> environment = new(StringComparer.Ordinal)
    {
        ["LeAnCiL_Certified_Library"] = "stale", ["leancil_cache_dir"] = "old",
        ["NUGET_FALLBACK_PACKAGES"] = "fallback", ["PATH"] = "keep"
    };
    PublishedRelease.ClearOverrides(environment);
    Check(environment.Count == 1 && environment["PATH"] == "keep", "Inherited mixed-case overrides");
    await CheckFirstUse(tag, scratch.FullName);
    await CheckFirstUse(ReleasePlan.For(key, "refs/tags/v1.2.3-rc.1", "push", null), scratch.FullName);
    await CheckFirstUse(main, scratch.FullName);
    await CheckFirstUse(main, scratch.FullName, expectedCalls: 12);
    await CheckFirstUse(tag, scratch.FullName, expectedCalls: 12);
    foreach (var (fault, calls) in new[] { ("stale", 5), ("proof hit", 5), ("no rebuild", 6),
        ("download", 6), ("no replay", 6), ("warm fallback", 5), ("wrong closure", 7), ("no modules", 7),
        ("no request", 7), ("wrong status", 7), ("ignored pin", 7), ("no reuse", 8), ("early request", 9),
        ("network", 11), ("second timeout", 11) })
        await CheckFirstUse(main, scratch.FullName, fault, calls);
    await CheckFirstUse(main, scratch.FullName, legacy: true);
    await CheckFirstUse(main, scratch.FullName, "toolchain", 0, legacy: true);
    await CheckFirstUse(main, scratch.FullName, "manual bundle", 0);
    foreach (var fault in new[] { "tag", "version", "digest", "toolchain", "missing producer",
        "commit", "missing commit", "fork", "manual bundle", "descriptor toolchain", "checkout toolchain",
        "mixed schema", "unknown schema", "missing source key" })
        await CheckFirstUse(tag, scratch.FullName, fault, 0);
    await CheckFirstUse(tag, scratch.FullName, "populated", 3);
    foreach (var fault in new[] { "fallback", "theorem", "manifest", "replay",
        "assembly", "identity", "proof", "library key" })
        await CheckFirstUse(tag, scratch.FullName, fault);
    var assets = scratch.CreateSubdirectory("release").FullName;
    foreach (var plan in new[] { manual, main, tag })
    {
        var packages = scratch.CreateSubdirectory("packages-" + plan.Version).FullName;
        var producer = Producer(plan);
        foreach (var runtime in ReleaseRuntimes)
        {
            var name = ReleaseAssetName(runtime, archiveKey);
            var archive = Path.Combine(assets, name);
            File.WriteAllText(archive, runtime);
            var asset = new CertifiedReleaseAsset(2, plan.Tag, runtime, archiveKey, name, new FileInfo(archive).Length,
                Sha(archive), key) { Provenance = producer };
            var descriptor = Path.Combine(assets, ReleaseDescriptorName(runtime));
            File.WriteAllText(descriptor, JsonSerializer.Serialize(asset, Json));
        }
        var files = CheckTool(plan, assets, packages);
        if (plan.Publish)
        {
            await CheckPublication(plan, files);
            await CheckPublication(plan, files, existing: true);
            await CheckPublication(plan, files, broken: true);
            await Recovery(plan, files, maintainer: !plan.MainPush);
        }
    }
    var expected = Producer(tag);
    Reject(() => tag.CheckLibraries(assets, expected with { WorkflowSha = new string('1', 40) }));
    Reject(() => tag.CheckLibraries(assets, expected with { WorkflowRef = Producer(manual).WorkflowRef }));
    Reject(() => main.CheckLibraries(assets, Producer(main)));
    Reject(() => (tag with { Source = archiveKey }).CheckLibraries(assets, expected));
    var path = Path.Combine(assets, ReleaseDescriptorName("win-x64"));
    var original = File.ReadAllBytes(path);
    var valid = JsonSerializer.Deserialize<CertifiedReleaseAsset>(original, Json)!;
    CertifiedReleaseAsset[] invalidAssets =
    [
        valid with { Schema = 1, Provenance = null },
        valid with { Schema = 3 },
        valid with { Provenance = null },
        valid with { Provenance = expected with { SourceRevision = new string('d', 40) } },
        valid with { Provenance = expected with { SourceKey = archiveKey } },
        valid with { Provenance = expected with { LeanToolchain = "leanprover/lean4:v4.0.0" } },
        valid with { Provenance = expected with { WorkflowRef = Producer(main).WorkflowRef } },
        valid with { Provenance = expected with { WorkflowSha = new string('d', 40) } },
        valid with { Provenance = expected with { RunId = "7654321" } },
        valid with { Provenance = expected with { EventName = "workflow_dispatch" } }
    ];
    foreach (var invalid in invalidAssets)
    {
        File.WriteAllBytes(path, JsonSerializer.SerializeToUtf8Bytes(invalid, Json));
        Reject(() => tag.CheckLibraries(assets, expected));
    }
    File.WriteAllBytes(path, original);
    var extra = Path.Combine(assets, "extra");
    File.WriteAllText(extra, "extra");
    Reject(() => tag.CheckLibraries(assets, expected));
    File.Delete(extra);
    File.WriteAllText(Path.Combine(assets, ReleaseAssetName("win-x64", archiveKey)), "win-arm");
    Reject(() => tag.CheckLibraries(assets, expected));
}
finally { scratch.Delete(recursive: true); }

Console.WriteLine($"PASS all {checks} release workflow checks");

sealed class InterruptedListing : HttpContent
{
    protected override Task SerializeToStreamAsync(Stream stream, TransportContext? context)
    {
        stream.Write("[{"u8);
        throw new IOException("Connection reset while reading an asset listing");
    }

    protected override bool TryComputeLength(out long length)
    {
        length = 0;
        return false;
    }
}

sealed class ReleaseServer(Func<HttpRequestMessage, HttpResponseMessage> respond) : HttpMessageHandler
{
    protected override Task<HttpResponseMessage> SendAsync(HttpRequestMessage request, CancellationToken cancellation)
    {
        var uri = request.RequestUri!;
        if (uri.Scheme != "https" || uri.Host is not ("api.github.com" or "uploads.github.com") ||
            !uri.AbsolutePath.StartsWith("/repos/owner/repo/releases", StringComparison.Ordinal) ||
            request.Headers.Authorization?.Parameter != "test" || !cancellation.CanBeCanceled)
            throw new Exception("Request outside the intended release repository or without a timeout");
        return Task.FromResult(respond(request));
    }
}
