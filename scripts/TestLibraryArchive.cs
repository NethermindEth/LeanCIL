#!/usr/bin/env dotnet
#:property PublishAot=false
#:include CI/CertifiedLibraryArchive.cs
#:include CI/ParallelZstandardStream.cs
#:include Verification/Verification.cs
#:include Checking/DeepChecks.cs
#:include Checking/FailureReports.cs
#:include Checking/LeanDiagnostics.cs
#:include Checking/BindingImage.cs
#:include Checking/DeepCheckInputs.cs
#:include ../Tests/DirectoryLinks.cs

using System.Formats.Tar;
using System.IO.Compression;

var root = Path.Combine(Path.GetTempPath(), "leancil-archive-test-" + Guid.NewGuid().ToString("N"));
Directory.CreateDirectory(root);
var source = Path.Combine(root, "source");
var download = Path.Combine(root, "download");
Directory.CreateDirectory(Path.Combine(source, ".lake", "bin"));
Directory.CreateDirectory(download);
File.WriteAllText(Path.Combine(source, "cache-manifest.json"), "{}");
var executable = Path.Combine(source, ".lake", "bin", "audit");
File.WriteAllText(executable, "test executable bytes");
if (!OperatingSystem.IsWindows()) File.SetUnixFileMode(executable, (UnixFileMode)0x1ed);
var manifest = CertifiedLibraryArchive.Digest(Path.Combine(source, "cache-manifest.json"));
var archive = Path.Combine(download, CertifiedLibraryArchive.FileName);
var checks = 0;
void Require(bool condition, string message)
{
    if (!condition) throw new Exception(message);
}
void RequireRejection(string name, Action action, string? diagnostic = null, bool decoding = false)
{
    try { action(); }
    catch (Exception error) when (error is InvalidDataException or IOException)
    {
        Require(diagnostic is null || error.Message.Contains(diagnostic), "Wrong rejection: " + error);
        Require(!decoding || error is EndOfStreamException or InvalidDataException,
            "Expected decoder failure: " + error);
        Require(!Directory.Exists(Path.Combine(root, "rejected")), "Rejected archive was published");
        return;
    }
    throw new Exception("Invalid archive accepted: " + name);
}
void Reject(string name, Action action, string? diagnostic = null, bool decoding = false)
{
    RequireRejection(name, action, diagnostic, decoding);
    checks++;
    Console.WriteLine("PASS " + name);
}
static byte[] Frames(ReadOnlySpan<byte> payload, int workers, int frameBytes)
{
    using var buffer = new MemoryStream();
    using (var compressor = new ParallelZstandardStream(buffer, workers, frameBytes)) compressor.Write(payload);
    return buffer.ToArray();
}
static byte[] Decode(byte[] archive)
{
    using var decoded = new MemoryStream();
    using (var decoder = new ZstandardStream(new MemoryStream(archive), CompressionMode.Decompress))
        decoder.CopyTo(decoded);
    return decoded.ToArray();
}
try
{
    if (OperatingSystem.IsLinux())
        Require(TryHardLink(executable, Sha(executable), Path.Combine(source, "hard link & alias")),
            "Could not create the hard-link fixture");
    Reject("archive inside the library", () => CertifiedLibraryArchive.Pack(source,
        Path.Combine(source, "nested", CertifiedLibraryArchive.FileName), manifest), "outside the library");
    // An archive spelled through a link into the library would be packed into itself.
    var intoSource = Path.Combine(root, "into source & %TEMP%");
    var junction = OperatingSystem.IsWindows() && TryJunction(intoSource, source);
    if (OperatingSystem.IsWindows() && !junction)
        Console.WriteLine("SKIP junction fixture: trying a directory symbolic link instead");
    if (junction || TryLinkDirectory(intoSource, source))
    {
        Require(File.Exists(Path.Combine(intoSource, "cache-manifest.json")), "Link did not resolve to the library");
        Reject("archive reached through a link into the library", () => CertifiedLibraryArchive.Pack(source,
            Path.Combine(intoSource, CertifiedLibraryArchive.FileName), manifest), "outside the library");
        Directory.Delete(intoSource);
        Require(File.Exists(executable), "Unlinking removed the target");
    }
    else Console.WriteLine("SKIP archive reached through a link: no directory link or junction could be made");
    var digest = CertifiedLibraryArchive.Pack(source, archive, manifest);
    var restored = Path.Combine(root, "restored");
    CertifiedLibraryArchive.RestoreRequired(download, restored + Path.DirectorySeparatorChar, manifest, digest);
    foreach (var (expectedManifest, expectedArchive) in
        new[] { (manifest, ""), ("", digest), (manifest, digest + "\n") })
        Reject("required archive needs two complete digests", () =>
            CertifiedLibraryArchive.RestoreRequired(source, Path.Combine(root, "rejected"),
                expectedManifest, expectedArchive), "Expected both producer digests");
    foreach (var path in Directory.EnumerateFiles(source, "*", SearchOption.AllDirectories))
    {
        var target = Path.Combine(restored, Path.GetRelativePath(source, path));
        Require(CertifiedLibraryArchive.Digest(path) == CertifiedLibraryArchive.Digest(target), "Changed file bytes");
        Require(new FileInfo(target).LinkTarget is null, "Restored link instead of independent file bytes");
        if (!OperatingSystem.IsWindows())
            Require(File.GetUnixFileMode(path) == File.GetUnixFileMode(target), "Changed executable mode");
    }
    checks++;
    Console.WriteLine("PASS complete payload, hidden files, executable modes and hard-link contents");
    void Restore(string expectedArchive, string? expectedManifest = null) =>
        CertifiedLibraryArchive.Restore(download, Path.Combine(root, "rejected"), expectedManifest ?? manifest,
            expectedArchive);
    Reject("missing archive digest", () => Restore(""));
    Reject("wrong archive digest before decompression", () => Restore(new string('0', 64)), "digest mismatch");
    Reject("wrong embedded manifest", () => Restore(digest, new string('0', 64)), "digest mismatch");
    var bytes = File.ReadAllBytes(archive);
    File.WriteAllBytes(archive, bytes[..(bytes.Length / 2)]);
    Reject("corrupted archive with original digest", () => Restore(digest), "digest mismatch");
    void RejectPayload(string name, byte[] payload, string? diagnostic = null)
    {
        File.WriteAllBytes(archive, payload);
        Reject(name, () => Restore(CertifiedLibraryArchive.Digest(archive)), diagnostic, decoding: true);
    }
    RejectPayload("truncated stream with matching digest", bytes[..(bytes.Length / 2)]);
    RejectPayload("missing last frame byte after the tar contents", bytes[..^1]);
    RejectPayload("trailing compressed data", [.. bytes, 0], "Unexpected data");
    RejectPayload("concatenated library archives", [.. bytes, .. bytes], "Unexpected data");
    byte[] Compress(ReadOnlySpan<byte> payload)
    {
        using var buffer = new MemoryStream();
        using (var compressor = new ZstandardStream(buffer, CompressionLevel.Fastest, leaveOpen: true))
            compressor.Write(payload);
        return buffer.ToArray();
    }
    var contents = Decode(bytes);
    const int blockSize = 512;
    foreach (var workers in new[] { 1, 3 })
        foreach (var frameBytes in new[] { 1, blockSize - 1, contents.Length - 1, contents.Length })
            Require(Decode(Frames(contents, workers, frameBytes)).AsSpan().SequenceEqual(contents),
                $"Changed payload with {workers} workers and frames of {frameBytes} bytes");
    checks++;
    Console.WriteLine("PASS payload split across frames");
    // Random bytes are stored as they are, so only a frame's checksum can reveal a changed one.
    var noise = new byte[2 * blockSize];
    new Random(1).NextBytes(noise);
    var stored = Frames(noise, workers: 2, blockSize);
    foreach (var changed in new[] { stored.Length / 4, 3 * stored.Length / 4 })
    {
        stored[changed] ^= 1;
        RequireRejection("changed byte in a frame", () => Decode(stored), decoding: true);
        stored[changed] ^= 1;
    }
    checks++;
    Console.WriteLine("PASS changed bytes in the first and last frame");
    // Disposal follows a failed write, for example on a full disk. It must neither write again nor hide that failure.
    foreach (var workers in new[] { 1, 3 })
    {
        var full = new FailingTarget();
        var reported = "";
        try
        {
            using var frames = new ParallelZstandardStream(full, workers, blockSize);
            try { frames.Write(new byte[(workers + 1) * blockSize]); }
            finally { frames.Write(new byte[blockSize]); }
        }
        catch (IOException error) { reported = error.Message; }
        Require(reported == "write 1" && full.Writes == 1, $"{full.Writes} writes with {workers} workers: {reported}");
    }
    checks++;
    Console.WriteLine("PASS a failed write is reported once and ends the archive");
    // The frames that remain are complete, so only the end of the tar can show that later ones are missing.
    var split = Frames(contents, workers: 2, blockSize);
    var cuts = Enumerable.Range(0, contents.Length / blockSize)
        .Select(kept => Frames(contents.AsSpan(0, kept * blockSize), workers: 2, blockSize).Length).ToArray();
    foreach (var length in cuts.Concat(Enumerable.Range(cuts[^1] + 1, split.Length - cuts[^1] - 1)))
    {
        File.WriteAllBytes(archive, split[..length]);
        RequireRejection($"first {length} of {split.Length} bytes of an archive of several frames",
            () => Restore(CertifiedLibraryArchive.Digest(archive)), decoding: true);
    }
    File.WriteAllBytes(archive, split);
    var joined = Path.Combine(root, "joined");
    CertifiedLibraryArchive.Restore(download, joined, manifest, CertifiedLibraryArchive.Digest(archive));
    Require(File.Exists(Path.Combine(joined, ".lake", "bin", "audit")), "Lost file from an archive of several frames");
    checks++;
    Console.WriteLine($"PASS {cuts.Length} archives without their last frames and every truncated last frame");
    File.WriteAllBytes(archive, Compress([.. contents, .. new byte[2 * blockSize]]));
    var padded = Path.Combine(root, "padded");
    CertifiedLibraryArchive.Restore(download, padded, manifest, CertifiedLibraryArchive.Digest(archive));
    Require(File.Exists(Path.Combine(padded, ".lake", "bin", "audit")), "Lost file from padded archive");
    Console.WriteLine("PASS whole zero blocks of tar record padding");
    checks++;
    RejectPayload("partial record padding", Compress([.. contents, 0]), "Unexpected data");
    RejectPayload("missing final tar block", Compress(contents.AsSpan(0, contents.Length - blockSize)));
    contents[^1] = 1;
    RejectPayload("nonzero last tar block", Compress(contents), "Unexpected data");
    bytes[^1] ^= 1;
    RejectPayload("changed frame checksum", bytes);
    File.Delete(archive);
    CertifiedLibraryArchive.Restore(source, Path.Combine(root, "legacy"), manifest, "");
    checks++;
    Console.WriteLine("PASS authenticated legacy raw artifact");
    Reject("raw artifact cannot replace a promised archive", () =>
        CertifiedLibraryArchive.Restore(source, Path.Combine(root, "rejected"), manifest, digest));
    if (OperatingSystem.IsLinux())
    {
        var link = Path.Combine(source, "symlink");
        File.CreateSymbolicLink(link, executable);
        Reject("source symlink", () => CertifiedLibraryArchive.Pack(source, archive, manifest), "Linked library entry");
        File.Delete(link);
    }

    foreach (var (name, type) in new[]
    {
        ("../escape", TarEntryType.RegularFile), ("/escape", TarEntryType.RegularFile),
        ("a\\escape", TarEntryType.RegularFile), ("C:/escape", TarEntryType.RegularFile),
        ("link", TarEntryType.SymbolicLink), ("hard", TarEntryType.HardLink),
        ("pipe", TarEntryType.Fifo), ("device", TarEntryType.CharacterDevice),
        ("duplicate", TarEntryType.RegularFile)
    })
    {
        using (var output = File.Create(archive))
        using (var compressed = new ZstandardStream(output, CompressionLevel.Fastest))
        using (var writer = new TarWriter(compressed))
        {
            using var manifestBytes = File.OpenRead(Path.Combine(source, "cache-manifest.json"));
            writer.WriteEntry(new PaxTarEntry(TarEntryType.RegularFile, "cache-manifest.json")
            {
                DataStream = manifestBytes
            });
            var entry = new PaxTarEntry(type, name);
            if (type is TarEntryType.SymbolicLink or TarEntryType.HardLink) entry.LinkName = "../escape";
            writer.WriteEntry(entry);
            if (name == "duplicate") writer.WriteEntry(new PaxTarEntry(type, name));
        }
        var diagnostic = name == "duplicate" ? "Duplicate library archive entry" :
            type == TarEntryType.RegularFile ? "Unsafe library archive path" : "Unsupported library archive entry";
        Reject("unsafe tar entry " + name, () => Restore(CertifiedLibraryArchive.Digest(archive)), diagnostic);
        Require(!File.Exists(Path.Combine(root, "escape")), "Archive escaped its staging directory");
    }
    Require(!Directory.EnumerateDirectories(root, "*.restore-*").Any(), "Failed staging directory survived");
    Console.WriteLine($"All {checks} library archive checks passed.");
}
finally
{
    Directory.Delete(root, recursive: true);
}

/// <summary>Fails every write and counts them.</summary>
sealed class FailingTarget : MemoryStream
{
    internal int Writes { get; private set; }

    public override void Write(byte[] buffer, int offset, int count) => throw new IOException("write " + ++Writes);
}
