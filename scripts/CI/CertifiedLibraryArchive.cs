using System.Diagnostics;
using System.Formats.Tar;
using System.IO.Compression;
using System.Security.Cryptography;
using System.Text.RegularExpressions;

/// <summary>Transports the complete certified library without trusting archive paths or embedded digests.</summary>
static partial class CertifiedLibraryArchive
{
    [GeneratedRegex(@"\A[0-9a-f]{64}\z")]
    private static partial Regex ProducerDigest { get; }

    public const string FileName = "certified-library.tar.zst";

    public static string Digest(string path)
    {
        using var stream = File.OpenRead(path);
        return Convert.ToHexStringLower(SHA256.HashData(stream));
    }

    static void RequireDigest(string path, string expected)
    {
        if (!ProducerDigest.IsMatch(expected) || Digest(path) != expected)
            throw new InvalidDataException("Certified library digest mismatch: " + path);
    }

    // Enumerating one directory at a time rejects links before descending through them.
    static IEnumerable<string> Files(string directory)
    {
        if ((File.GetAttributes(directory) & FileAttributes.ReparsePoint) != 0)
            throw new InvalidDataException("Linked library entry: " + directory);
        foreach (var entry in Directory.EnumerateFileSystemEntries(directory))
        {
            var attributes = File.GetAttributes(entry);
            if ((attributes & FileAttributes.ReparsePoint) != 0)
                throw new InvalidDataException("Linked library entry: " + entry);
            if ((attributes & FileAttributes.Directory) != 0)
            {
                foreach (var file in Files(entry)) yield return file;
            }
            else yield return entry;
        }
    }

    /// <summary>Streams all files, including hidden files and independent hard-link contents, into one archive.</summary>
    public static string Pack(string source, string archive, string manifestDigest)
    {
        source = Path.GetFullPath(source);
        archive = Path.GetFullPath(archive);
        RequireDigest(Path.Combine(source, "cache-manifest.json"), manifestDigest);
        // An archive reached through a link into the library would be packed into itself.
        if (File.Exists(archive) || Directory.Exists(archive) || Program.Inside(source, archive))
            throw new InvalidDataException("Archive must be new and outside the library");
        Directory.CreateDirectory(Path.GetDirectoryName(archive)!);
        var output = new FileStream(archive, FileMode.CreateNew, FileAccess.Write, FileShare.None);
        try
        {
            using (output) WriteArchive(source, output);
            RequireDigest(Path.Combine(source, "cache-manifest.json"), manifestDigest);
            return Digest(archive);
        }
        catch
        {
            File.Delete(archive);
            throw;
        }
    }

    static void WriteArchive(string source, Stream output)
    {
        var options = new ZstandardCompressionOptions { Quality = 4, AppendChecksum = true };
        using var compressed = new ZstandardStream(output, options, leaveOpen: true);
        using var writer = new TarWriter(compressed, TarEntryFormat.Pax, leaveOpen: true);
        foreach (var path in Files(source))
        {
            using var contents = File.OpenRead(path);
            var name = Path.GetRelativePath(source, path).Replace('\\', '/');
            var entry = new PaxTarEntry(TarEntryType.RegularFile, name) { DataStream = contents };
            if (!OperatingSystem.IsWindows()) entry.Mode = File.GetUnixFileMode(path) & (UnixFileMode)0x1ff;
            writer.WriteEntry(entry);
        }
    }

    static string EntryPath(string root, string name)
    {
        if (name.Contains('\\') || name.Contains(':') || name.StartsWith('/') ||
            name.Split('/').Any(part => part == ".."))
            throw new InvalidDataException("Unsafe library archive path: " + name);
        var relative = string.Join(Path.DirectorySeparatorChar,
            name.Split('/').Where(part => part.Length != 0 && part != "."));
        var path = Path.GetFullPath(Path.Combine(root, relative));
        if (path != root && !path.StartsWith(root + Path.DirectorySeparatorChar, StringComparison.Ordinal))
            throw new InvalidDataException("Library archive path escapes destination: " + name);
        return path;
    }

    static void Extract(string archive, string staging)
    {
        using var input = File.OpenRead(archive);
        using var source = new ZstandardStream(input, CompressionMode.Decompress, leaveOpen: true);
        using var reader = new TarReader(source, leaveOpen: true);
        var seen = new HashSet<string>(Program.CollidingLocationComparer);
        while (reader.GetNextEntry() is { } entry)
        {
            var path = EntryPath(staging, entry.Name);
            if (!seen.Add(path)) throw new InvalidDataException("Duplicate library archive entry: " + entry.Name);
            if (entry.EntryType == TarEntryType.Directory) Directory.CreateDirectory(path);
            else if (entry.EntryType is TarEntryType.RegularFile or TarEntryType.V7RegularFile)
            {
                Directory.CreateDirectory(Path.GetDirectoryName(path)!);
                using (var output = new FileStream(path, FileMode.CreateNew)) entry.DataStream?.CopyTo(output);
                if (!OperatingSystem.IsWindows()) File.SetUnixFileMode(path, entry.Mode & (UnixFileMode)0x1ff);
            }
            else throw new InvalidDataException("Unsupported library archive entry: " + entry.EntryType);
        }

        // TarReader stops at the first end block. Require another, allowing full zero blocks of record padding.
        const int blockSize = 512;
        Span<byte> block = stackalloc byte[blockSize];
        source.ReadExactly(block);
        while (!block.ContainsAnyExcept((byte)0))
        {
            int read = source.ReadAtLeast(block, blockSize, throwOnEndOfStream: false);
            if (read == 0 && input.Position == input.Length) return;
            if (read != blockSize) break;
        }
        throw new InvalidDataException("Unexpected data at the end of the library archive");
    }

    /// <summary>Consumer workers always require a packed archive and both producer digests.</summary>
    public static void RestoreRequired(string download, string destination, string manifest, string archive)
    {
        if (!ProducerDigest.IsMatch(manifest) || !ProducerDigest.IsMatch(archive))
            throw new InvalidDataException("Expected both producer digests.");
        Restore(download, destination, manifest, archive);
    }

    /// <summary>Authenticates before decompression, then publishes only a complete, path-safe library.</summary>
    public static void Restore(string download, string destination, string manifestDigest, string archiveDigest)
    {
        download = Path.GetFullPath(download);
        destination = Path.TrimEndingDirectorySeparator(Path.GetFullPath(destination));
        if (Directory.Exists(destination) || File.Exists(destination))
            throw new InvalidDataException("Library restore destination already exists");
        var archive = Path.Combine(download, FileName);
        var packed = archiveDigest.Length != 0;
        var elapsed = Stopwatch.StartNew();
        if (packed) RequireDigest(archive, archiveDigest);
        else
        {
            if (File.Exists(archive)) throw new InvalidDataException("Library archive has no trusted digest");
            RequireDigest(Path.Combine(download, "cache-manifest.json"), manifestDigest);
        }
        Console.WriteLine($"Library restore authentication: {elapsed.Elapsed.TotalSeconds:F3}s");
        elapsed.Restart();
        var staging = destination + ".restore-" + Guid.NewGuid().ToString("N");
        Directory.CreateDirectory(staging);
        try
        {
            if (packed) Extract(archive, staging);
            else
            {
                foreach (var path in Files(download))
                {
                    var target = EntryPath(staging, Path.GetRelativePath(download, path).Replace('\\', '/'));
                    Directory.CreateDirectory(Path.GetDirectoryName(target)!);
                    File.Copy(path, target);
                }
            }
            Console.WriteLine($"Library restore extraction: {elapsed.Elapsed.TotalSeconds:F3}s");
            elapsed.Restart();
            RequireDigest(Path.Combine(staging, "cache-manifest.json"), manifestDigest);
            Directory.Move(staging, destination);
            Console.WriteLine($"Library restore publication: {elapsed.Elapsed.TotalSeconds:F3}s");
        }
        finally
        {
            if (Directory.Exists(staging)) Directory.Delete(staging, recursive: true);
        }
    }
}
