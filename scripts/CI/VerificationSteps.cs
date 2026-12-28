using System.Diagnostics;
using System.Security.Cryptography;

/// <summary>Steps shared by hosted verification jobs. Only checked-out code runs before authentication.</summary>
internal static class VerificationSteps
{
    internal const string Fixtures = "artifacts/verification-fixtures";
    internal const string Extractor = Fixtures + "/Extractor";
    internal const string Library = "artifacts/certified-library";

    /// <summary>Run dotnet directly and retain both streams in the job log and optional transcript.</summary>
    internal static int Dotnet(string[] arguments, TextWriter? transcript = null)
    {
        var start = new ProcessStartInfo("dotnet")
        {
            UseShellExecute = false,
            RedirectStandardOutput = true,
            RedirectStandardError = true
        };
        foreach (var argument in arguments) start.ArgumentList.Add(argument);
        using var process = Process.Start(start) ?? throw new IOException("Could not start dotnet.");
        async Task Copy(StreamReader source, TextWriter destination)
        {
            while (await source.ReadLineAsync() is { } line)
            {
                destination.WriteLine(line);
                transcript?.WriteLine(line);
            }
        }
        Task.WaitAll(Copy(process.StandardOutput, Console.Out), Copy(process.StandardError, Console.Error));
        process.WaitForExit();
        return process.ExitCode;
    }

    /// <summary>Reuse a trusted donor, try an incremental build on a miss, then build from scratch.</summary>
    internal static int Prepare(string library, string digest, bool replayed, string output, Func<string[], int> run)
    {
        int PrepareLibrary(params string[] options) =>
            run(["run", "--file", "scripts/PrepareLibrary.cs", "--", library, .. options]);

        if (digest.Length != 0)
        {
            var reuse = replayed ? PrepareLibrary("--reuse", digest, "--producer-replayed")
                : PrepareLibrary("--reuse", digest);
            if (reuse == 0)
            {
                File.AppendAllText(output, "reused=true\n");
                return 0;
            }
            var donor = library + "-donor";
            Directory.Move(library, donor);
            if (PrepareLibrary("--incremental", donor, digest) == 0) return 0;
        }
        if (Directory.Exists(library)) Directory.Delete(library, recursive: true);
        return PrepareLibrary();
    }

    /// <summary>The ordinary and precompiled extractors must agree on both generated Lean files.</summary>
    internal static int CompareExtractors(Func<string[], int> run)
    {
        using var sample = new TemporaryDirectory();
        int Extract(string directory, string target) => run([Path.Combine(directory, "Nethermind.LeanCIL.dll"),
            "extract", "Examples/Assembly/bin/Examples.dll", "Examples.IntegerMath::AbsInt64(long)", target]);
        var ordinary = Path.Combine(sample.Path, "ordinary");
        var ready = Path.Combine(sample.Path, "ready");
        int result = Extract("Extractor/bin", ordinary);
        if (result != 0) return result;
        result = Extract(Extractor, ready);
        if (result != 0) return result;
        foreach (var name in new[] { "Extracted.lean", "Symbols.lean" })
            if (!File.ReadAllBytes(Path.Combine(ordinary, name)).AsSpan()
                .SequenceEqual(File.ReadAllBytes(Path.Combine(ready, name))))
                throw new InvalidDataException("Precompiled extractor differs on " + name);
        return 0;
    }

    sealed class TemporaryDirectory : IDisposable
    {
        public string Path { get; } = Directory.CreateTempSubdirectory("LeanCIL extract ").FullName;
        public void Dispose() => Directory.Delete(Path, recursive: true);
    }

    static string Digest(string path)
    {
        using var stream = File.OpenRead(path);
        return Convert.ToHexStringLower(SHA256.HashData(stream));
    }

    static IEnumerable<string> Files(string directory)
    {
        if ((File.GetAttributes(directory) & FileAttributes.ReparsePoint) != 0)
            throw new InvalidDataException("Linked fixture directory: " + directory);
        foreach (var path in Directory.EnumerateFileSystemEntries(directory))
        {
            var attributes = File.GetAttributes(path);
            if ((attributes & FileAttributes.ReparsePoint) != 0)
                throw new InvalidDataException("Linked fixture: " + path);
            if (attributes.HasFlag(FileAttributes.Directory))
            {
                foreach (var file in Files(path)) yield return file;
            }
            else yield return path;
        }
    }

    /// <summary>Bind the tools and their relative paths, excluding the checksum list itself.</summary>
    internal static string[] Checksums(string root, params string[] directories) => directories.SelectMany(Files)
        .Select(path => (Path: path, Name: Path.GetRelativePath(root, path).Replace('\\', '/')))
        .Where(file => file.Name != Fixtures + "/checksums.sha256")
        .Select(file => Digest(file.Path) + "  " + file.Name)
        .Order(StringComparer.Ordinal).ToArray();

    /// <summary>Check the isolated download before publishing any executable into the checkout.</summary>
    internal static void Authenticate(string download, string root, string expected, bool precompiled)
    {
        var checksums = Path.Combine(download, Fixtures, "checksums.sha256");
        if (Digest(checksums) != expected)
            throw new InvalidDataException("Unexpected fixture checksum file.");
        var actual = Checksums(download, download);
        if (actual.Length == 0 || !actual.SequenceEqual(File.ReadAllLines(checksums)))
            throw new InvalidDataException("Prepared fixtures differ from the producer.");
        foreach (var directory in new[] { "Extractor/bin", "Examples/Assembly/bin", Fixtures })
        {
            var destination = Path.Combine(root, directory);
            Directory.CreateDirectory(Path.GetDirectoryName(destination)!);
            Directory.Move(Path.Combine(download, directory), destination);
        }
        if (!precompiled) return;
        var extractor = Path.Combine(root, Extractor);
        foreach (var source in Files(extractor))
        {
            var destination = Path.Combine(root, "Extractor/bin", Path.GetRelativePath(extractor, source));
            Directory.CreateDirectory(Path.GetDirectoryName(destination)!);
            File.Copy(source, destination, overwrite: true);
        }
    }

    internal static void Coverage(string directory, string output, bool includeChanges = true)
    {
        var summary = Path.Combine(directory, "summary.md");
        var changes = Path.Combine(directory, "changes.txt");
        if (File.Exists(summary)) File.AppendAllText(output, File.ReadAllText(summary));
        if (includeChanges && File.Exists(changes))
            File.AppendAllText(output, "\n```text\n" + File.ReadAllText(changes) + "\n```\n");
    }
}
