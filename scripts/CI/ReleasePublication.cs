using System.IO.Compression;
using System.Net;
using System.Text.Json;
using System.Text.RegularExpressions;
using System.Xml.Linq;

partial class Program
{
    [GeneratedRegex(@"\A[A-Za-z0-9][A-Za-z0-9._-]*\z")]
    private static partial Regex ReleaseTagPattern { get; }

    [GeneratedRegex(@"\A[A-Za-z0-9-]+/[A-Za-z0-9_][A-Za-z0-9_.-]*\z")]
    private static partial Regex ReleaseRepositoryPattern { get; }

    static readonly string[] ReleaseRuntimes = ["linux-x64", "win-x64", "osx-arm64"];
    const string PackageId = "Nethermind.LeanCIL";

    sealed record ReleasePlan(string Source, string Tag, string Version, bool MainPush, bool Publish)
    {
        public const string MarkerPrefix = "<!-- LeanCIL certified library ";
        public string Marker => MarkerPrefix + Source + " -->";
        public string PackageName => $"{PackageId}.{Version}.nupkg";

        public static ReleasePlan For(string key, string reference, string trigger, string? input)
        {
            if (!Sha256Pattern.IsMatch(key)) throw new InvalidDataException("Invalid source key.");
            var tagged = reference.StartsWith("refs/tags/v", StringComparison.Ordinal);
            var main = reference == "refs/heads/main" && trigger == "push";
            var tag = tagged ? reference["refs/tags/".Length..] : main ? MainReleaseTag(key) :
                string.IsNullOrEmpty(input) ? "v0.0.0-manual" : input;
            var version = main ? "0.1.0-main." + key[..12] : tag.StartsWith('v') ? tag[1..] : tag;
            if (version.Length == 0 || !ReleaseTagPattern.IsMatch(tag))
                throw new InvalidDataException("Invalid release tag or package version.");
            return new(key, tag, version, main, tagged || main);
        }

        public string[] Outputs(bool needed) =>
        [
            "source-key=" + Source, "release-tag=" + Tag, "package-version=" + Version,
            "prerelease=" + (!Publish || MainPush ? "true" : "false"),
            "publish-needed=" + (needed ? "true" : "false")
        ];

        /// <summary>Keep the exact descriptor bytes validated against each archive before packing.</summary>
        public CheckedLibraries CheckLibraries(string directory, ReleaseProvenance expected)
        {
            if (expected.SourceKey != Source || !expected.ValidFor(Tag) || Publish && !expected.OfficialFor(Tag))
                throw new InvalidDataException("Workflow provenance differs from the planned release.");
            var root = new DirectoryInfo(directory);
            var archives = new List<FileInfo>();
            var descriptors = new List<(FileInfo File, byte[] Bytes)>();
            foreach (var runtime in ReleaseRuntimes)
            {
                var descriptor = new FileInfo(Path.Combine(directory, ReleaseDescriptorName(runtime)));
                var bytes = File.ReadAllBytes(descriptor.FullName);
                var asset = JsonSerializer.Deserialize<CertifiedReleaseAsset>(bytes, Json);
                if (asset?.Tag != Tag || asset.Schema != 2 || asset.Provenance != expected ||
                    asset.LibraryKey == null || !Sha256Pattern.IsMatch(asset.LibraryKey) ||
                    !ValidReleaseAsset(asset, asset.LibraryKey, runtime))
                    throw new InvalidDataException("Invalid release descriptor for " + runtime);
                var archive = new FileInfo(Path.Combine(directory, asset.Archive));
                if (archive.Length != asset.ArchiveBytes || Sha(archive.FullName) != asset.ArchiveSha256)
                    throw new InvalidDataException("Release archive does not match descriptor for " + runtime);
                archives.Add(archive);
                descriptors.Add((descriptor, bytes));
            }
            if (root.GetFileSystemInfos().Length != archives.Count + descriptors.Count)
                throw new InvalidDataException("Unexpected files in the release directory.");
            return new(archives, descriptors, expected, this);
        }
    }

    sealed record CheckedLibraries(List<FileInfo> Archives, List<(FileInfo File, byte[] Bytes)> Descriptors,
        ReleaseProvenance Provenance, ReleasePlan Plan)
    {
        public static string VerificationRoot(ZipArchive package)
        {
            var commands = package.Entries.Where(entry =>
                entry.FullName.Split('/') is ["tools", { Length: > 0 }, "any", "Nethermind.LeanCIL.dll"]).ToArray();
            if (commands is not [var command]) throw new InvalidDataException("Expected one packaged LeanCIL command.");
            return command.FullName[..^command.Name.Length] + "verification/";
        }

        public static Stream Entry(ZipArchive package, string path)
        {
            var entries = package.Entries.Where(entry =>
                entry.FullName.Replace('\\', '/').Equals(path, StringComparison.OrdinalIgnoreCase)).ToArray();
            if (entries is not [var one] || one.FullName != path)
                throw new InvalidDataException("Expected one package entry at " + path);
            return one.Open();
        }

        // A main release can serve a later revision with the same library sources.
        // The producing commit must agree with the tool's own package metadata.
        public static string CheckPackage(ZipArchive package, string directory, ReleaseProvenance? provenance,
            string version)
        {
            using var specification = Entry(package, PackageId + ".nuspec");
            var root = XElement.Load(specification);
            var ns = root.Name.Namespace;
            if (root.Name.LocalName != "package" || root.Elements(ns + "metadata").ToArray() is not [var metadata] ||
                metadata.Elements(ns + "id").ToArray() is not [var id] || id.Value != PackageId ||
                metadata.Elements(ns + "version").ToArray() is not [var packageVersion] ||
                packageVersion.Value != version)
                throw new InvalidDataException("Package ID or version differs from the requested release.");
            using var pin = new StreamReader(Entry(package, directory + "lean-toolchain"));
            var toolchain = pin.ReadToEnd().Trim();
            if (toolchain.Length == 0 || toolchain.IndexOfAny(['\r', '\n']) >= 0)
                throw new InvalidDataException("Invalid packaged Lean toolchain.");
            if (provenance != null && (provenance.LeanToolchain != toolchain ||
                metadata.Elements(ns + "repository").ToArray() is not [var repository] ||
                (string?)repository.Attribute("commit") != provenance.SourceRevision))
                throw new InvalidDataException("Packaged toolchain or repository commit differs from the descriptor.");
            return toolchain;
        }

        /// <summary>The installed CLI reads its pinned descriptors from its own verification directory.</summary>
        public FileInfo[] WithTool(string packages)
        {
            var tools = new DirectoryInfo(packages).GetFiles("*.nupkg");
            if (tools is not [var tool] || tool.Name != Plan.PackageName)
                throw new InvalidDataException("Expected one tool package named " + Plan.PackageName);
            using var package = ZipFile.OpenRead(tool.FullName);
            var root = VerificationRoot(package);
            CheckPackage(package, root, Provenance, Plan.Version);
            var expected = Descriptors.ToDictionary(item => root + item.File.Name, item => item.Bytes,
                StringComparer.Ordinal);
            foreach (var entry in package.Entries)
            {
                var name = Path.GetFileName(entry.FullName.Replace('\\', '/'));
                if (!name.StartsWith("certified-library-release.", StringComparison.OrdinalIgnoreCase) ||
                    !name.EndsWith(".json", StringComparison.OrdinalIgnoreCase)) continue;
                if (!expected.Remove(entry.FullName, out var bytes))
                    throw new InvalidDataException("Unexpected or duplicate packaged descriptor " + entry.FullName);
                if (!DescriptorMatches(entry, bytes))
                    throw new InvalidDataException("Packaged descriptor differs from the release: " + entry.FullName);
            }
            if (expected.Count != 0)
                throw new InvalidDataException("Missing packaged descriptors: " + string.Join(", ", expected.Keys));
            // Upload the archives and tool before their descriptors on a new release.
            return [.. Archives, tool, .. Descriptors.Select(item => item.File)];
        }

        static bool DescriptorMatches(ZipArchiveEntry entry, byte[] expected)
        {
            if (entry.Length != expected.Length) return false;
            using var stream = entry.Open();
            var actual = new byte[expected.Length];
            stream.ReadExactly(actual);
            return stream.ReadByte() == -1 && actual.AsSpan().SequenceEqual(expected);
        }
    }

    sealed class GitHubReleases : IDisposable
    {
        readonly HttpClient client;
        readonly string repository;
        static readonly TimeSpan RequestLimit = TimeSpan.FromSeconds(30);
        static readonly TimeSpan UploadLimit = TimeSpan.FromMinutes(5);

        public GitHubReleases(string repository, string token, HttpMessageHandler handler)
        {
            if (!ReleaseRepositoryPattern.IsMatch(repository))
                throw new InvalidDataException("Invalid release repository.");
            this.repository = repository;
            client = new HttpClient(handler)
            {
                BaseAddress = new UriBuilder("https", "api.github.com") { Path = $"/repos/{repository}/" }.Uri,
                Timeout = UploadLimit
            };
            client.DefaultRequestHeaders.Authorization = new("Bearer", token);
            client.DefaultRequestHeaders.UserAgent.ParseAdd("LeanCIL/1.0");
        }

        public void Dispose() => client.Dispose();

        static long ReleaseId(JsonElement release, string tag, bool draft)
        {
            var id = release.GetProperty("id").GetInt64();
            if (id <= 0 || release.GetProperty("tag_name").GetString() != tag ||
                release.GetProperty("draft").GetBoolean() != draft)
                throw new InvalidDataException("Unexpected GitHub release.");
            return id;
        }

        async Task<long?> Find(string tag)
        {
            using var timeout = new CancellationTokenSource(RequestLimit);
            using var result = await client.GetAsync("releases/tags/" + Uri.EscapeDataString(tag), timeout.Token);
            if (result.StatusCode == HttpStatusCode.NotFound) return null;
            result.EnsureSuccessStatusCode();
            return ReleaseId(await result.Content.ReadFromJsonAsync<JsonElement>(timeout.Token), tag, draft: false);
        }

        async IAsyncEnumerable<JsonElement> Entries(string resource)
        {
            const int pageSize = 100;
            for (int page = 1; ; page++)
            {
                using var timeout = new CancellationTokenSource(RequestLimit);
                var path = $"{resource}?per_page={pageSize}&page={page}";
                using var response = await client.GetAsync(path, timeout.Token);
                response.EnsureSuccessStatusCode();
                var items = await response.Content.ReadFromJsonAsync<JsonElement>(timeout.Token);
                foreach (var entry in items.EnumerateArray()) yield return entry;
                if (items.GetArrayLength() < pageSize) yield break;
            }
        }

        sealed record Asset(long Id, bool Uploaded, string? Digest);

        async Task<Dictionary<string, Asset>> Assets(long release)
        {
            var assets = new Dictionary<string, Asset>(StringComparer.Ordinal);
            await foreach (var entry in Entries($"releases/{release}/assets"))
            {
                var name = entry.GetProperty("name").GetString()!;
                var id = entry.GetProperty("id").GetInt64();
                if (id <= 0) throw new InvalidDataException("Invalid release asset ID.");
                var digest = entry.TryGetProperty("digest", out var value) ? value.GetString() : null;
                assets.Add(name, new(id, entry.GetProperty("state").GetString() == "uploaded", digest));
            }
            return assets;
        }

        static bool ArchiveFor(string name, string runtime)
        {
            // Each runtime has its own library key, distinct from the source key in the release tag.
            var stem = Path.GetFileNameWithoutExtension(name);
            var key = stem[(stem.LastIndexOf('-') + 1)..];
            return Sha256Pattern.IsMatch(key) && name == ReleaseAssetName(runtime, key);
        }

        /// <summary>Return null for a complete inventory. Keep a missing upload until last during repair
        /// so a later push can still detect an interrupted replacement of the other files.</summary>
        static Func<FileInfo, bool>? RepairLast(ReleasePlan plan, IReadOnlyDictionary<string, Asset> assets)
        {
            bool Uploaded(string name) => assets.GetValueOrDefault(name)?.Uploaded == true;
            if (ReleaseRuntimes.Any(runtime => !Uploaded(ReleaseDescriptorName(runtime))))
                return file => file.Extension == ".json" && !Uploaded(file.Name);
            if (!Uploaded(plan.PackageName)) return file => file.Name == plan.PackageName;
            foreach (var runtime in ReleaseRuntimes)
                if (!assets.Any(item => item.Value.Uploaded && ArchiveFor(item.Key, runtime)))
                    return file => ArchiveFor(file.Name, runtime);
            return null;
        }

        public async Task<bool> Complete(ReleasePlan plan) =>
            await Find(plan.Tag) is long id && RepairLast(plan, await Assets(id)) is null;

        static string MainNotes(ReleasePlan plan, string commit) =>
            plan.Marker + "\n\n" +
                $"Certified LeanCIL libraries ({string.Join(", ", ReleaseRuntimes)}) for source key " +
                $"`{plan.Source}` built from `{commit}`. Download `certified-library-release.*.json` " +
                "into a pinned directory and set `LEANCIL_CERTIFIED_LIBRARY_DESCRIPTOR`, " +
                "or install the attached `leancil` tool package.";

        async Task<long> CreateDraft(ReleasePlan plan, string commit)
        {
            object data = plan.MainPush
                ? new { tag_name = plan.Tag, name = "Certified library " + plan.Source, target_commitish = commit,
                    draft = true, prerelease = true, body = MainNotes(plan, commit) }
                : new { tag_name = plan.Tag, name = plan.Tag, draft = true, body = plan.Marker + "\n\n",
                    generate_release_notes = true };
            using var timeout = new CancellationTokenSource(RequestLimit);
            using var created = await client.PostAsJsonAsync("releases", data, timeout.Token);
            created.EnsureSuccessStatusCode();
            var release = await created.Content.ReadFromJsonAsync<JsonElement>(timeout.Token);
            return ReleaseId(release, plan.Tag, draft: true);
        }

        async Task<(long Id, bool Draft, bool Publish)> Destination(ReleasePlan plan, string commit)
        {
            if (await Find(plan.Tag) is long published) return (published, false, false);
            // The by-tag endpoint omits drafts. Resume an interrupted run without publishing a maintainer's draft.
            await foreach (var release in Entries("releases"))
            {
                if (release.GetProperty("tag_name").GetString() != plan.Tag) continue;
                var draft = release.GetProperty("draft").GetBoolean();
                var notes = release.GetProperty("body").GetString() ?? "";
                var own = draft && release.GetProperty("author").GetProperty("login").GetString() ==
                    "github-actions[bot]" && notes.StartsWith(ReleasePlan.MarkerPrefix, StringComparison.Ordinal);
                if (own && !notes.StartsWith(plan.Marker, StringComparison.Ordinal))
                    throw new InvalidDataException("The release draft belongs to a different library source key.");
                return (ReleaseId(release, plan.Tag, draft), draft, own);
            }
            return (await CreateDraft(plan, commit), true, true);
        }

        static bool Transient(Exception error) => error is TaskCanceledException or HttpIOException ||
            error is HttpRequestException http && (http.StatusCode == null ||
                (int)http.StatusCode is 408 or 429 or >= 500);

        async Task Upload(long release, FileInfo file, Asset? existing)
        {
            const int attempts = 3;
            for (int attempt = 1; ; attempt++)
            {
                try
                {
                    // A lost response can leave either a complete upload or a partial starter asset.
                    if (attempt > 1) existing = (await Assets(release)).GetValueOrDefault(file.Name);
                    if (existing is { Uploaded: true, Digest: not null } &&
                        existing.Digest == "sha256:" + Sha(file.FullName))
                        return;
                    await UploadOnce(release, file, existing);
                    return;
                }
                catch (Exception error) when (attempt < attempts && Transient(error))
                {
                    await Task.Delay(TimeSpan.FromSeconds(attempt));
                }
            }
        }

        async Task UploadOnce(long release, FileInfo file, Asset? existing)
        {
            // The upload token goes only to GitHub's fixed upload host, never a URL from release metadata.
            var url = new UriBuilder("https", "uploads.github.com")
            {
                Path = $"/repos/{repository}/releases/{release}/assets",
                Query = "name=" + Uri.EscapeDataString(file.Name)
            };
            using var content = new StreamContent(file.OpenRead());
            content.Headers.ContentType = new("application/octet-stream");
            if (existing != null)
            {
                using var timeout = new CancellationTokenSource(RequestLimit);
                using var deleted = await client.DeleteAsync("releases/assets/" + existing.Id, timeout.Token);
                if (deleted.StatusCode != HttpStatusCode.NotFound) deleted.EnsureSuccessStatusCode();
            }
            using var result = await client.PostAsync(url.Uri, content);
            result.EnsureSuccessStatusCode();
            var saved = await result.Content.ReadFromJsonAsync<JsonElement>();
            if (saved.GetProperty("name").GetString() != file.Name ||
                saved.GetProperty("state").GetString() != "uploaded" ||
                saved.GetProperty("size").GetInt64() != file.Length)
                throw new InvalidDataException("GitHub did not accept the complete asset " + file.Name);
        }

        public async Task Publish(ReleasePlan plan, string commit, FileInfo[] files)
        {
            if (!plan.Publish || !RevisionPattern.IsMatch(commit))
                throw new InvalidDataException("Invalid release ref or commit.");
            if (plan.MainPush && !files.Any(file => file.Name == plan.PackageName))
                throw new InvalidDataException("Missing planned main package " + plan.PackageName);
            var (id, draft, publish) = await Destination(plan, commit);
            var assets = await Assets(id);
            if (plan.MainPush && !draft)
            {
                // A newer push can publish this key before a failed-job rerun reuses an old plan.
                var repairLast = RepairLast(plan, assets);
                if (repairLast is null) return;
                files = files.OrderBy(repairLast).ToArray();
            }
            foreach (var file in files) await Upload(id, file, assets.GetValueOrDefault(file.Name));
            if (!publish) return;
            using var timeout = new CancellationTokenSource(RequestLimit);
            // A later push can resume this draft with a different extractor but the same library key.
            object update = plan.MainPush
                ? new { draft = false, target_commitish = commit, body = MainNotes(plan, commit) }
                : new { draft = false };
            using var result = await client.PatchAsJsonAsync($"releases/{id}", update, timeout.Token);
            result.EnsureSuccessStatusCode();
            if (ReleaseId(await result.Content.ReadFromJsonAsync<JsonElement>(timeout.Token), plan.Tag, false) != id)
                throw new InvalidDataException("Unexpected published release ID.");
        }
    }
}
