#!/usr/bin/env dotnet
#:property PublishAot=false
#:include Verification/FixtureFailures.cs
#:include CI/ElanInstaller.cs
#:include CI/ToolchainArchive.cs
#:include CI/ParallelZstandardStream.cs

using System.Formats.Tar;
using System.IO.Compression;
using System.Net;
using System.Reflection;
using System.Runtime.InteropServices;
using System.Security.Cryptography;

if (args is ["--child", var exit])
{
    if (exit == "wait") await Task.Delay(Timeout.Infinite);
    Environment.ExitCode = int.Parse(exit);
    return;
}

var checks = 0;
var root = Directory.CreateTempSubdirectory("LeanCIL tools & ");
void Require(bool condition, string label)
{
    if (!condition) throw new InvalidOperationException(label);
    checks++;
}

void Reject<T>(Action action, string label) where T : Exception
{
    try { action(); }
    catch (T) { checks++; return; }
    throw new InvalidOperationException(label);
}

static string Sha(byte[] bytes) => Convert.ToHexStringLower(SHA256.HashData(bytes));

void Assets()
{
    foreach (var rid in new[] { "linux-x64", "linux-arm64", "osx-arm64", "win-x64" })
    {
        var asset = ElanInstaller.ForRuntime(rid);
        var windows = rid == "win-x64";
        Require(asset.Name.EndsWith(".zip", StringComparison.Ordinal) == windows &&
            asset.Sha256.Length == 64 && asset.Sha256.All(char.IsAsciiHexDigitLower), "Unexpected asset " + rid);
        var dir = root.CreateSubdirectory(rid).FullName;
        using var buffer = new MemoryStream();
        byte[] content = [1, 2, 3];
        if (windows)
        {
            using var zip = new ZipArchive(buffer, ZipArchiveMode.Create, leaveOpen: true);
            using var entry = zip.CreateEntry("elan-init.exe").Open();
            entry.Write(content);
        }
        else
        {
            using var gzip = new GZipStream(buffer, CompressionLevel.Fastest, leaveOpen: true);
            using var tar = new TarWriter(gzip);
            tar.WriteEntry(new PaxTarEntry(TarEntryType.RegularFile, "elan-init")
            {
                DataStream = new MemoryStream(content)
            });
        }
        var bytes = buffer.ToArray();
        Reject<InvalidDataException>(() => asset.Extract(bytes, dir), "Wrong installer digest");
        Require(!Directory.EnumerateFileSystemEntries(dir).Any(), "Extracted unverified installer");
        byte[] invalid = [0, 1, 2];
        Reject<InvalidDataException>(() => (asset with { Sha256 = Sha(invalid) }).Extract(invalid, dir),
            "Malformed installer");
        var file = (asset with { Sha256 = Sha(bytes) }).Extract(bytes, dir);
        Require(File.ReadAllBytes(file).SequenceEqual(content), "Changed installer bytes");
    }
    Reject<PlatformNotSupportedException>(() => ElanInstaller.ForRuntime("unknown"), "Accepted an unknown platform");
}

async Task Commands()
{
    Require(ElanInstaller.DownloadTimeout == TimeSpan.FromSeconds(150) &&
        ElanInstaller.ToolTimeout == TimeSpan.FromMinutes(3), "Unbounded download or toolchain check");
    var installer = ElanInstaller.ForRuntime("linux-x64");
    int delays = 0;
    Task Delay(TimeSpan pause)
    {
        Require(pause == TimeSpan.FromSeconds(30), "Unexpected retry pause");
        delays++;
        return Task.CompletedTask;
    }
    foreach (var successes in new[] { true, false })
    {
        delays = 0;
        using var handler = new Download(successes);
        using var client = new HttpClient(handler);
        try
        {
            var bytes = await installer.Download(client, Delay);
            Require(successes && bytes.Length == 3, "An unsuccessful download supplied an installer");
        }
        catch (HttpRequestException) when (!successes) { }
        Require(handler.Attempts == 2 && delays == 1, "Wrong download retry count");
    }

    int attempts = 0;
    delays = 0;
    await ElanInstaller.Check(root.FullName, true, Delay, (path, arguments, token) =>
    {
        Require(token.CanBeCanceled && arguments is ["--version"], "Missing timeout or version check");
        var tool = Path.GetFileNameWithoutExtension(path);
        attempts++;
        if (attempts == 1 && tool == "lean") throw new InvalidOperationException();
        Require(tool == (attempts == 2 ? "lean" : "lake"), "Missing second version check");
        return Task.FromResult("version");
    });
    Require(attempts == 3 && delays == 1, "Wrong tool retry count");
    delays = 0;
    try
    {
        await ElanInstaller.Check(root.FullName, true, Delay, (_, _, _) => throw new OperationCanceledException());
        throw new Exception("Timed out command passed");
    }
    catch (OperationCanceledException) { Require(delays == 1, "Not exactly one retry"); }

    var child = Assembly.GetExecutingAssembly().Location;
    try
    {
        await ElanInstaller.Run("dotnet", [child, "--child", "13"], CancellationToken.None);
        throw new Exception("Ignored tool failure");
    }
    catch (InvalidOperationException error) { Require(error.Message.Contains("13"), "Lost tool exit code"); }
    using var timeout = new CancellationTokenSource(TimeSpan.FromMilliseconds(500));
    try
    {
        await ElanInstaller.Run("dotnet", [child, "--child", "wait"], timeout.Token);
        throw new Exception("Ignored tool timeout");
    }
    catch (OperationCanceledException) { checks++; }
}

void Archive()
{
    var home = root.CreateSubdirectory("elan").FullName;
    string Write(string relative, string text)
    {
        var path = Path.Combine(home, relative);
        Directory.CreateDirectory(Path.GetDirectoryName(path)!);
        File.WriteAllText(path, text);
        return path;
    }
    var launcher = Write("bin/elan", "launcher");
    Write("bin/lake", "Lake");
    Write("settings.toml", "settings");
    var checker = Write("toolchains/v1/bin/leanchecker", "checker");
    var prefix = Path.Combine(home, "toolchains", "v1");
    var archive = Path.Combine(root.FullName, ToolchainArchive.Name);
    var pin = Path.Combine(root.FullName, "lean-toolchain");
    File.WriteAllText(pin, "toolchain");
    var pinDigest = ToolchainArchive.Digest(pin);
    var target = Path.Combine(root.FullName, "worker");
    if (OperatingSystem.IsLinux())
        Require(Link(launcher, Path.Combine(home, "bin/lean")) == 0, "Cannot create launcher link");
    else Write("bin/lean", "launcher");
    if (!OperatingSystem.IsWindows())
    {
        File.CreateSymbolicLink(Path.Combine(prefix, "bin", "alias"), "leanchecker");
        Reject<InvalidDataException>(() => ToolchainArchive.Pack(home, prefix, archive), "Non-executable checker");
        File.SetUnixFileMode(checker, UnixFileMode.UserRead | UnixFileMode.UserExecute);
    }
    Reject<InvalidDataException>(() => ToolchainArchive.Pack(home, root.FullName, archive), "Unknown prefix");
    var digest = ToolchainArchive.Pack(home, prefix, archive);
    Reject<IOException>(() => ToolchainArchive.Pack(home, prefix, archive), "Overwrote an existing archive");
    void Restore(string expected) => ToolchainArchive.Restore(archive, pin, expected, pinDigest, target);
    File.AppendAllText(pin, "changed");
    Reject<InvalidDataException>(() => Restore(digest), "Changed toolchain pin");
    File.WriteAllText(pin, "toolchain");
    var bytes = File.ReadAllBytes(archive);
    File.WriteAllBytes(archive, bytes[..^1]);
    Reject<InvalidDataException>(() => Restore(digest), "Changed artifact");
    try
    {
        Restore(ToolchainArchive.Digest(archive));
        throw new Exception("Partial compressed frame accepted");
    }
    catch (Exception error) when (error is InvalidDataException or IOException) { checks++; }
    Require(!Directory.Exists(target), "Published invalid toolchain");
    using var decoded = new MemoryStream();
    using (var decoder = new ZstandardStream(new MemoryStream(bytes), CompressionMode.Decompress))
        decoder.CopyTo(decoded);
    var contents = decoded.ToArray();
    const int blockSize = 512;
    byte[] Frames(int length)
    {
        using var frames = new MemoryStream();
        using (var compressor = new ParallelZstandardStream(frames, workers: 2, blockSize))
            compressor.Write(contents, 0, length);
        return frames.ToArray();
    }
    // The frames that remain are complete, so only the end of the tar can show that later ones are missing.
    var split = Frames(contents.Length);
    var cuts = Enumerable.Range(0, contents.Length / blockSize).Select(kept => Frames(kept * blockSize).Length)
        .ToArray();
    foreach (var length in cuts.Concat(Enumerable.Range(cuts[^1] + 1, split.Length - cuts[^1] - 1)))
    {
        File.WriteAllBytes(archive, split[..length]);
        try { Restore(ToolchainArchive.Digest(archive)); }
        catch (Exception error) when (error is InvalidDataException or EndOfStreamException) { continue; }
        throw new InvalidOperationException($"Accepted the first {length} of {split.Length} archive bytes");
    }
    Require(!Directory.Exists(target), "Published a toolchain without its last frame");
    File.WriteAllBytes(archive, split);
    Restore(ToolchainArchive.Digest(archive));
    Directory.Delete(target, recursive: true);
    File.WriteAllBytes(archive, bytes);
    Restore(digest);
    Require(File.ReadAllText(Path.Combine(target, "bin", "lean")) == "launcher", "Wrong launcher");
    if (!OperatingSystem.IsWindows())
    {
        var copy = Path.Combine(target, "toolchains/v1/bin/leanchecker");
        Require(File.GetUnixFileMode(copy) == File.GetUnixFileMode(checker), "Lost executable bit");
        Require(new FileInfo(Path.Combine(target, "toolchains/v1/bin/alias")).LinkTarget == "leanchecker",
            "Lost symbolic link");
    }
    if (OperatingSystem.IsLinux())
    {
        File.WriteAllText(Path.Combine(target, "bin", "elan"), "updated");
        Require(File.ReadAllText(Path.Combine(target, "bin", "lean")) == "updated", "Lost launcher hard link");
    }
}

try
{
    Assets();
    await Commands();
    Archive();
    Console.WriteLine($"PASS all {checks} toolchain checks");
}
finally
{
    root.Delete(recursive: true);
}

[DllImport("libc", EntryPoint = "link", SetLastError = true)]
static extern int Link(string existing, string target);

sealed class Download(bool succeeds) : HttpMessageHandler
{
    internal int Attempts { get; private set; }

    protected override Task<HttpResponseMessage> SendAsync(HttpRequestMessage request, CancellationToken cancellation)
    {
        var ok = ++Attempts == 2 && succeeds;
        return Task.FromResult(new HttpResponseMessage(ok ? HttpStatusCode.OK : HttpStatusCode.ServiceUnavailable)
        {
            Content = new ByteArrayContent([1, 2, 3])
        });
    }
}
