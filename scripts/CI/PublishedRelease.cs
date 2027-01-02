using System.Diagnostics;
using System.IO.Compression;
using System.Runtime.InteropServices;
using System.Security.Cryptography;
using System.Text.Json;
using System.Text.Json.Serialization;
using System.Text.RegularExpressions;
using System.Xml.Linq;

partial class Program
{
    /// <summary>Check a public package as a first-time user, without a producer or a preloaded library.</summary>
    static partial class PublishedRelease
    {
        const string DownloadRoot = "https://github.com/NethermindEth/LeanCIL/releases/download/";

        [GeneratedRegex(@"\Av[0-9]+\.[0-9]+\.[0-9]+(?:-[a-zA-Z0-9.-]+)?\z")]
        private static partial Regex VersionTag { get; }

        [GeneratedRegex(@"\Acertified-library-[0-9a-f]{12}\z")]
        private static partial Regex LibraryTag { get; }

        public sealed record Measurement(string tag, string version, string packageSha256, long packageBytes,
            string runtime, string toolchain, string archive, long archiveBytes, string libraryKey,
            string libraryBuild, string theorem, string assemblySha256, double packageDownloadSeconds,
            double installSeconds, double buildSeconds, double extractSeconds, double verifySeconds,
            double libraryOpenSeconds, double libraryReplaySeconds, double totalSeconds)
        {
            [JsonIgnore(Condition = JsonIgnoreCondition.WhenWritingNull)]
            public FollowUp[]? followUps { get; init; }
        }

        public sealed record FollowUp(string check, string libraryBuild, double verifySeconds);

        public static void RequireLocal(string? ci, string? actions)
        {
            if (string.Equals(ci, "true", StringComparison.OrdinalIgnoreCase) ||
                string.Equals(actions, "true", StringComparison.OrdinalIgnoreCase))
                throw new InvalidOperationException("Run this check locally. CI builds the library from source.");
        }

        static string Version(string tag)
        {
            if (VersionTag.IsMatch(tag)) return tag[1..];
            if (LibraryTag.IsMatch(tag)) return "0.1.0-main." + tag[^12..];
            throw new InvalidDataException(
                "Expected vMAJOR.MINOR.PATCH with an optional prerelease suffix or certified-library-<key prefix>.");
        }

        static (CertifiedReleaseAsset Asset, string Toolchain) Inspect(byte[] bytes, string tag, string version)
        {
            using var package = new ZipArchive(new MemoryStream(bytes), ZipArchiveMode.Read);
            var directory = CheckedLibraries.VerificationRoot(package);
            var runtime = RuntimeInformation.RuntimeIdentifier;
            using var descriptor = CheckedLibraries.Entry(package, directory + ReleaseDescriptorName(runtime));
            var asset = JsonSerializer.Deserialize<CertifiedReleaseAsset>(descriptor, Json);
            if (asset?.Tag != tag || asset.LibraryKey is null || !Sha256Pattern.IsMatch(asset.LibraryKey) ||
                !ValidReleaseAsset(asset, asset.LibraryKey, runtime) ||
                asset.Provenance is { } producer && !producer.OfficialFor(tag))
                throw new InvalidDataException("Expected a descriptor for " + tag + " on " + runtime);
            var toolchain = CheckedLibraries.CheckPackage(package, directory, asset.Provenance, version);
            if (toolchain != File.ReadAllText(At("lean-toolchain")).Trim())
                throw new InvalidDataException("The package and checkout pin different Lean toolchains.");
            return (asset, toolchain);
        }

        static IEnumerable<JsonElement> SuccessfulEvents(string directory) =>
            Directory.EnumerateFiles(directory, "*.jsonl").SelectMany(File.ReadLines)
                .Select(line => JsonSerializer.Deserialize<JsonElement>(line))
                .Where(row => row.GetProperty("exitCode").GetInt32() == 0);

        // The opening interval includes the download, validation, kernel replay and local installation.
        static (double Open, double Replay) LibraryTimes(string directory)
        {
            var events = SuccessfulEvents(directory).ToArray();
            double Duration(params string[] stages)
            {
                var times = events.Where(row => stages.Contains(row.GetProperty("stage").GetString()))
                    .Select(row => row.GetProperty("durationSeconds").GetDouble()).ToArray();
                if (times.Length == 0 || times.Any(seconds => !double.IsFinite(seconds) || seconds < 0))
                    throw new InvalidDataException("Missing or invalid trace for " + stages[0]);
                return times.Sum();
            }
            return (Duration("Opening certified Lean verification library"),
                Duration("Joint kernel replay of reused Lean verification library",
                    "Kernel replay of reused Lean verification library"));
        }

        static Report ReadAddReport(string output, string assembly, string proof)
        {
            var certificate = Path.Combine(output, "verified.json");
            if (!File.Exists(certificate)) throw new InvalidDataException("Missing Add certificate.");
            var text = File.ReadAllText(certificate);
            var report = ReadCertificate(text, BindingMode.Default, out var error) ??
                throw new InvalidDataException("Invalid Add certificate: " + error);
            if (report.theorem != "ExampleProof.correctness" || report.assemblySha256 != Sha(assembly) ||
                report.identitySha256 != Sha(Path.Combine(output, "identity.json")) ||
                report.inputs?.GetValueOrDefault("proof:" + proof) != Sha(proof) ||
                string.IsNullOrWhiteSpace(report.theoremAudit) || string.IsNullOrWhiteSpace(report.extractionAudit))
                throw new InvalidDataException("The certificate does not match the checked Add example.");
            return report;
        }

        static void CheckInstallation(Report report, string cache, CertifiedReleaseAsset asset)
        {
            if (report.libraryBuild != "release")
                throw new InvalidDataException("Expected the downloaded library, got " + report.libraryBuild);
            if (report.libraryKey != asset.LibraryKey)
                throw new InvalidDataException("The certificate names a different library key.");
            if (Sha(Path.Combine(cache, asset.LibraryKey, "cache-manifest.json")) != asset.ManifestSha256)
                throw new InvalidDataException("The installed library differs from the package-pinned manifest.");
        }

        /// <summary>Exercise the installed tool with its warm cache and with three unusable release pins.</summary>
        static FollowUp[] CheckFallbacks(DirectoryInfo work, string output, CertifiedReleaseAsset asset,
            Func<ProcessStartInfo> verify, Func<ProcessStartInfo, string> execute, Func<Report> readReport)
        {
            FollowUp Probe(string name, string? option = null, CertifiedReleaseAsset? pin = null,
                string? expectedError = null)
            {
                var command = verify();
                command.RedirectStandardError = true;
                var trace = work.CreateSubdirectory("trace-" + name).FullName;
                command.Environment["LEANCIL_TRACE_DIRECTORY"] = trace;
                if (option is not null) command.ArgumentList.Add(option);
                DirectoryInfo? coldCache = null;
                if (pin is not null)
                {
                    coldCache = work.CreateSubdirectory("cache-" + name);
                    command.Environment["LEANCIL_CACHE_DIR"] = coldCache.FullName;
                    var descriptor = Path.Combine(work.FullName, name + ".json");
                    File.WriteAllBytes(descriptor, JsonSerializer.SerializeToUtf8Bytes(pin, Json));
                    command.Environment["LEANCIL_CERTIFIED_LIBRARY_DESCRIPTOR"] = descriptor;
                }

                // A previous successful command left a valid certificate for these same inputs.
                File.Delete(Path.Combine(output, "verified.json"));
                var clock = Stopwatch.StartNew();
                var messages = execute(command);
                clock.Stop();
                var report = readReport();
                CheckFollowUp(name, report, asset, trace, messages, expectedError);
                if (coldCache is not null)
                {
                    // A first result may use only the import closure. Completion must leave a usable full library.
                    command.Environment.Remove("LEANCIL_CERTIFIED_LIBRARY_DESCRIPTOR");
                    command.ArgumentList.Add("--fresh");
                    var reuse = work.CreateSubdirectory("reuse-" + name).FullName;
                    command.Environment["LEANCIL_TRACE_DIRECTORY"] = reuse;
                    File.Delete(Path.Combine(output, "verified.json"));
                    var reuseMessages = execute(command);
                    CheckFollowUp("reuse-" + name, readReport(), asset, reuse, reuseMessages, null);
                    // The enclosing workspace cleanup retries if a file is still held by a child.
                    try { coldCache.Delete(recursive: true); }
                    catch (Exception error) when (error is IOException or UnauthorizedAccessException) { }
                }
                return new(name, report.libraryBuild!, clock.Elapsed.TotalSeconds);
            }

            // A local pin can name a missing tag without claiming that the producer used that tag.
            var unavailable = asset with
            {
                Schema = 1, Provenance = null, Tag = "v0.0.0-missing-" + Guid.NewGuid().ToString("N")
            };
            var other = asset.Runtime == "linux-x64" ? "win-x64" : "linux-x64";
            var incompatible = asset with { Runtime = other, Archive = ReleaseAssetName(other, asset.LibraryKey) };
            var digest = asset.ArchiveSha256;
            var mismatch = asset with { ArchiveSha256 = (digest[0] == '0' ? "1" : "0") + digest[1..] };
            return
            [
                Probe("fresh", "--fresh"),
                Probe("rebuild", "--rebuild-library"),
                Probe("missing", pin: unavailable, expectedError: "404 (Not Found)"),
                Probe("incompatible", pin: incompatible,
                    expectedError: "Certified library descriptor does not match the runtime"),
                Probe("digest", pin: mismatch, expectedError: "Release archive identity or integrity mismatch")
            ];
        }

        static void CheckFollowUp(string name, Report report, CertifiedReleaseAsset asset, string trace,
            string messages, string? expectedError)
        {
            const string fallback = "Certified library download unavailable; building from sources. ";
            var downloading = messages.Contains("Downloading certified Lean verification library",
                StringComparison.Ordinal);
            var reasons = messages.Split('\n').Where(line => line.Contains(fallback, StringComparison.Ordinal))
                .ToArray();
            var expectedFallback = expectedError is null ? reasons.Length == 0 :
                reasons.Length > 0 && reasons.All(line => line.Contains(expectedError, StringComparison.Ordinal));
            if (downloading != (name is "missing" or "digest") || !expectedFallback)
                throw new InvalidDataException("Unexpected download or fallback reason for " + name);

            var key = asset.LibraryKey;
            if (report.libraryBuild == "closure")
            {
                if (report.libraryModules is not { Length: > 0 } modules)
                    throw new InvalidDataException("Missing import closure for " + name);
                key = ClosureKey(key, modules);
            }
            else if (report.libraryModules is not null)
                throw new InvalidDataException("Unexpected import closure for " + name);
            var expected = expectedError is not null
                ? report.libraryBuild is "closure" or "fresh"
                : report.libraryBuild == (name == "rebuild" ? "fresh" : "cache");
            if (!expected || report.libraryKey != key)
                throw new InvalidDataException($"Unexpected library for {name}: {report.libraryBuild}");

            var stages = SuccessfulEvents(trace).Select(row => row.GetProperty("stage").GetString()!).ToArray();
            if (!stages.Any(stage => stage.StartsWith("Checking Proof: ", StringComparison.Ordinal)))
                throw new InvalidDataException("Missing fresh proof check for " + name);
            if (report.libraryBuild == "cache") return;
            var library = report.libraryBuild == "closure"
                ? "the framework modules the proof imports" : "fresh Lean verification library";
            var replayed = stages.Contains("Joint kernel replay of " + library) ||
                stages.Contains("Kernel replay of " + library);
            if (!stages.Contains("Building " + library) || !replayed)
                throw new InvalidDataException("Missing source build or replay for " + name);
        }

        public static void ClearOverrides(IDictionary<string, string?> environment)
        {
            foreach (var name in environment.Keys.Where(name =>
                         name.StartsWith("LEANCIL_", StringComparison.OrdinalIgnoreCase)).ToArray())
                environment.Remove(name);
            environment.Remove("NUGET_FALLBACK_PACKAGES");
        }

        public static async Task<Measurement> Check(string tag, string digest, Func<Uri, Task<byte[]>> download,
            Func<ProcessStartInfo, string> execute, bool checkFallbacks = false)
        {
            var version = Version(tag);
            if (!Sha256Pattern.IsMatch(digest)) throw new InvalidDataException("Expected a trusted SHA-256.");
            var filename = $"{PackageId}.{version}.nupkg";
            var clock = Stopwatch.StartNew();
            var bytes = await download(new Uri(DownloadRoot + tag + "/" + filename));
            double downloadSeconds = clock.Elapsed.TotalSeconds;
            if (Convert.ToHexStringLower(SHA256.HashData(bytes)) != digest)
                throw new InvalidDataException("The published tool differs from the trusted package SHA-256.");
            var (asset, toolchain) = Inspect(bytes, tag, version);
            var work = Directory.CreateTempSubdirectory("lc-");
            try
            {
                string PathFor(string name) => Path.Combine(work.FullName, name);
                var feed = work.CreateSubdirectory("feed").FullName;
                File.WriteAllBytes(Path.Combine(feed, filename), bytes);
                var config = PathFor("NuGet.Config");
                new XElement("configuration",
                    new XElement("packageSources", new XElement("clear"),
                        new XElement("add", new XAttribute("key", "release"), new XAttribute("value", feed))),
                    new XElement("fallbackPackageFolders", new XElement("clear"))).Save(config);
                var tools = PathFor("tools");
                var cli = Path.Combine(tools, OperatingSystem.IsWindows() ? "leancil.exe" : "leancil");
                var cache = work.CreateSubdirectory("cache").FullName;
                var trace = work.CreateSubdirectory("trace").FullName;
                ProcessStartInfo Prepare(string command, params string[] arguments)
                {
                    ProcessStartInfo start = new(command)
                    {
                        UseShellExecute = false, WorkingDirectory = command == cli ? work.FullName : Root
                    };
                    foreach (var argument in arguments) start.ArgumentList.Add(argument);
                    var env = start.Environment;
                    ClearOverrides(env);
                    env["DOTNET_CLI_HOME"] = PathFor("cli");
                    env["NUGET_PACKAGES"] = PathFor("packages");
                    env["ELAN_TOOLCHAIN"] = toolchain;
                    env["LEANCIL_CACHE_DIR"] = cache;
                    if (arguments[0] == "verify") env["LEANCIL_TRACE_DIRECTORY"] = trace;
                    return start;
                }

                double Run(string command, params string[] arguments)
                {
                    var startTime = clock.Elapsed;
                    execute(Prepare(command, arguments));
                    return (clock.Elapsed - startTime).TotalSeconds;
                }

                var install = Run("dotnet", "tool", "install", PackageId, "--version", version,
                    "--tool-path", tools, "--configfile", config);
                var build = Run("dotnet", "build", At("Examples/Assembly"), "-c", "Release",
                    "--disable-build-servers", "--artifacts-path", PathFor("build"), "--output", PathFor("example"),
                    "-p:RestoreConfigFile=" + config);
                var assembly = Path.Combine(PathFor("example"), "Examples.dll");
                var proof = PathFor("Add.lean");
                File.Copy(At("Examples/Proofs/Add.lean"), proof);
                var output = PathFor("Add");
                var extract = Run(cli, "extract", assembly, "Arithmetic::Add(ulong,ulong)", output);
                if (Directory.EnumerateFileSystemEntries(cache).Any())
                    throw new InvalidDataException("Expected an empty library cache before verification.");
                var verify = Run(cli, "verify", output, "--proof", proof);
                double total = clock.Elapsed.TotalSeconds;
                Report ReadReport() => ReadAddReport(output, assembly, proof);
                var report = ReadReport();
                CheckInstallation(report, cache, asset);
                var (open, replay) = LibraryTimes(trace);
                var result = new Measurement(tag, version, digest, bytes.LongLength, asset.Runtime, toolchain,
                    asset.Archive, asset.ArchiveBytes, asset.LibraryKey, report.libraryBuild!, report.theorem,
                    report.assemblySha256, downloadSeconds, install, build, extract, verify, open, replay, total);
                if (!checkFallbacks) return result;
                return result with
                {
                    followUps = CheckFallbacks(work, output, asset,
                        () => Prepare(cli, "verify", output, "--proof", proof), execute, ReadReport)
                };
            }
            finally
            {
                try { work.Delete(recursive: true); }
                catch (Exception error) when (error is IOException or UnauthorizedAccessException)
                {
                    Console.Error.WriteLine($"Could not remove {work.FullName}. {error.Message}");
                }
            }
        }
    }
}
