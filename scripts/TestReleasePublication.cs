#!/usr/bin/env dotnet
#:property PublishAot=false
#:include Verification/Verification.cs
#:include Checking/DeepChecks.cs
#:include Checking/FailureReports.cs
#:include Checking/LeanDiagnostics.cs
#:include Checking/BindingImage.cs
#:include Checking/DeepCheckInputs.cs
#:include CI/ReleasePublication.cs

using System.IO.Compression;
using System.Net;
using System.Text.Json;

var key = new string('b', 64);
var commit = new string('c', 40);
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

async Task CheckPlanning(bool complete)
{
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
        return Data(ReleaseRuntimes.Select((runtime, index) => new
        {
            id = 101 + index, name = ReleaseDescriptorName(runtime),
            state = index > 0 || complete ? "uploaded" : "starter"
        }));
    }));
    Check(await api.Complete(main.Tag) == complete && calls == 3, "Incomplete release skipped or page missed");
}

await CheckPlanning(false);
await CheckPlanning(true);
using (var absent = new GitHubReleases("owner/repo", "test", new ReleaseServer(_ => new(HttpStatusCode.NotFound))))
    Check(!await absent.Complete(main.Tag), "Skipped a missing release");
using (var failed = new GitHubReleases("owner/repo", "test", new ReleaseServer(_ => new(HttpStatusCode.Forbidden))))
{
    try { await failed.Complete(main.Tag); throw new Exception("Ignored GitHub error"); }
    catch (HttpRequestException) { checks++; }
}
using (var unused = new GitHubReleases("owner/repo", "test", new ReleaseServer(_ => throw new Exception("Unexpected"))))
{
    try { await unused.Publish(manual, commit, []); throw new Exception("Manual release"); }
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
        if (request.Method == HttpMethod.Delete && path == releases + "/assets/3")
        {
            Check(saved.Remove(files[2].Name), "No partial upload");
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
        if (index == 3 && !maintainer) throw new HttpRequestException("Connection reset after upload");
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

FileInfo[] CheckTool(ReleasePlan plan, string assets, string packages)
{
    const string root = "tools/net11.0/any/";
    var command = (root + "Nethermind.LeanCIL.dll", Array.Empty<byte>());
    var pins = ReleaseRuntimes.Select(ReleaseDescriptorName).Select(name =>
        (Name: root + "verification/" + name, Bytes: File.ReadAllBytes(Path.Combine(assets, name)))).ToArray();
    var libraries = plan.CheckLibraries(assets);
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
    RejectTool(pins);
    RejectTool([command, command, .. pins]);
    RejectTool([command, .. rest]);
    RejectTool([command, .. pins, first]);
    RejectTool([command, .. pins, (first.Name.ToUpperInvariant(), first.Bytes)]);
    RejectTool([command, .. pins, (root + "verification/" + ReleaseDescriptorName("linux-arm64"), first.Bytes)]);
    RejectTool([command, (root + ReleaseDescriptorName(ReleaseRuntimes[0]), first.Bytes), .. rest]);
    RejectTool([command, (first.Name, changed), .. rest]);
    RejectTool([command, (first.Name, [.. first.Bytes, (byte)'\n']), .. rest]);
    WriteTool(tool, [command, .. pins]);
    var files = libraries.WithTool(packages);
    Check(files.Length == 2 * pins.Length + 1 && files[pins.Length].FullName == tool &&
        files.TakeLast(pins.Length).All(file => file.Extension == ".json"), "Descriptor order");
    return files;
}

await ChangedTag();
var scratch = Directory.CreateTempSubdirectory("LeanCIL release ");
try
{
    var assets = scratch.CreateSubdirectory("release").FullName;
    foreach (var plan in new[] { manual, main, tag })
    {
        var packages = scratch.CreateSubdirectory("packages-" + plan.Version).FullName;
        foreach (var runtime in ReleaseRuntimes)
        {
            var name = ReleaseAssetName(runtime, key);
            var archive = Path.Combine(assets, name);
            File.WriteAllText(archive, runtime);
            var asset = new CertifiedReleaseAsset(1, plan.Tag, runtime, key, name, new FileInfo(archive).Length,
                Sha(archive), key);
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
    Reject(() => main.CheckLibraries(assets));
    var extra = Path.Combine(assets, "extra");
    File.WriteAllText(extra, "extra");
    Reject(() => tag.CheckLibraries(assets));
    File.Delete(extra);
    File.WriteAllText(Path.Combine(assets, ReleaseAssetName("win-x64", key)), "win-arm");
    Reject(() => tag.CheckLibraries(assets));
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
