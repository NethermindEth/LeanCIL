using System.Diagnostics;
using System.IO.Compression;
using System.Runtime.InteropServices;
using System.Security.Cryptography;
using System.Text.Json;
using System.Text.RegularExpressions;
using System.Xml.Linq;

partial class Program
{
    /// <summary>Check a public package as a first-time user, without a producer or a preloaded library.</summary>
    static partial class PublishedRelease
    {
        const string PackageId = "Nethermind.LeanCIL";
        const string DownloadRoot = "https://github.com/NethermindEth/LeanCIL/releases/download/";

        [GeneratedRegex(@"\Av[0-9]+\.[0-9]+\.[0-9]+(?:-[a-zA-Z0-9.-]+)?\z")]
        private static partial Regex VersionTag { get; }

        [GeneratedRegex(@"\Acertified-library-[0-9a-f]{12}\z")]
        private static partial Regex LibraryTag { get; }

        public sealed record Measurement(string tag, string version, string packageSha256, long packageBytes,
            string runtime, string toolchain, string archive, long archiveBytes, string libraryKey,
            string libraryBuild, string theorem, string assemblySha256, double packageDownloadSeconds,
            double installSeconds, double buildSeconds, double extractSeconds, double verifySeconds,
            double libraryOpenSeconds, double libraryReplaySeconds, double totalSeconds);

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
            Stream Entry(string path)
            {
                var entries = package.Entries.Where(entry =>
                    entry.FullName.Equals(path, StringComparison.OrdinalIgnoreCase)).ToArray();
                if (entries is not [var one] || one.FullName != path)
                    throw new InvalidDataException("Expected one package entry at " + path);
                return one.Open();
            }
            using var specification = Entry(PackageId + ".nuspec");
            var root = XElement.Load(specification);
            var ns = root.Name.Namespace;
            var metadata = root.Element(ns + "metadata");
            if ((string?)metadata?.Element(ns + "id") != PackageId ||
                (string?)metadata?.Element(ns + "version") != version)
                throw new InvalidDataException("Package ID or version differs from the requested release.");

            var directory = CheckedLibraries.VerificationRoot(package);
            var runtime = RuntimeInformation.RuntimeIdentifier;
            using var descriptor = Entry(directory + ReleaseDescriptorName(runtime));
            var asset = JsonSerializer.Deserialize<CertifiedReleaseAsset>(descriptor, Json);
            if (asset?.Tag != tag || asset.LibraryKey is null || !ReleaseKeyPattern.IsMatch(asset.LibraryKey) ||
                !ValidReleaseAsset(asset, asset.LibraryKey, runtime))
                throw new InvalidDataException("Expected a descriptor for " + tag + " on " + runtime);
            using var pin = new StreamReader(Entry(directory + "lean-toolchain"));
            var toolchain = pin.ReadToEnd().Trim();
            if (toolchain.Length == 0 || toolchain.IndexOfAny(['\r', '\n']) >= 0)
                throw new InvalidDataException("Invalid packaged Lean toolchain.");
            if (toolchain != File.ReadAllText(At("lean-toolchain")).Trim())
                throw new InvalidDataException("The package and checkout pin different Lean toolchains.");
            return (asset, toolchain);
        }

        // The opening interval includes the download, validation, kernel replay and local installation.
        static (double Open, double Replay) LibraryTimes(string directory)
        {
            var events = Directory.EnumerateFiles(directory, "*.jsonl").SelectMany(File.ReadLines)
                .Select(line => JsonSerializer.Deserialize<JsonElement>(line))
                .Where(row => row.GetProperty("exitCode").GetInt32() == 0).ToArray();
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

        static Report CheckCertificate(string output, string assembly, string proof, string cache,
            CertifiedReleaseAsset asset)
        {
            var text = File.ReadAllText(Path.Combine(output, "verified.json"));
            var report = ReadCertificate(text, BindingMode.Default, out var error) ??
                throw new InvalidDataException("Invalid Add certificate: " + error);
            if (report.libraryBuild != "release")
                throw new InvalidDataException("Expected the downloaded library, got " + report.libraryBuild);
            if (report.libraryKey != asset.LibraryKey)
                throw new InvalidDataException("The certificate names a different library key.");
            if (report.theorem != "ExampleProof.correctness" || report.assemblySha256 != Sha(assembly) ||
                report.identitySha256 != Sha(Path.Combine(output, "identity.json")) ||
                report.inputs?.GetValueOrDefault("proof:" + proof) != Sha(proof) ||
                string.IsNullOrWhiteSpace(report.theoremAudit) || string.IsNullOrWhiteSpace(report.extractionAudit))
                throw new InvalidDataException("The certificate does not match the checked Add example.");
            if (Sha(Path.Combine(cache, asset.LibraryKey, "cache-manifest.json")) != asset.ManifestSha256)
                throw new InvalidDataException("The installed library differs from the package-pinned manifest.");
            return report;
        }

        public static void ClearOverrides(IDictionary<string, string?> environment)
        {
            foreach (var name in environment.Keys.Where(name =>
                         name.StartsWith("LEANCIL_", StringComparison.OrdinalIgnoreCase)).ToArray())
                environment.Remove(name);
            environment.Remove("NUGET_FALLBACK_PACKAGES");
        }

        public static async Task<Measurement> Check(string tag, string digest, Func<Uri, Task<byte[]>> download,
            Action<ProcessStartInfo> execute)
        {
            var version = Version(tag);
            if (!ReleaseKeyPattern.IsMatch(digest)) throw new InvalidDataException("Expected a trusted SHA-256.");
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
                double Run(string command, params string[] arguments)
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
                    var startTime = clock.Elapsed;
                    execute(start);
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
                var report = CheckCertificate(output, assembly, proof, cache, asset);
                var (open, replay) = LibraryTimes(trace);
                return new(tag, version, digest, bytes.LongLength, asset.Runtime, toolchain, asset.Archive,
                    asset.ArchiveBytes, asset.LibraryKey, report.libraryBuild!, report.theorem, report.assemblySha256,
                    downloadSeconds, install, build, extract, verify, open, replay, total);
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
