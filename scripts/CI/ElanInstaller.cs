using System.Diagnostics;
using System.Formats.Tar;
using System.IO.Compression;
using System.Security.Cryptography;

/// <summary>One independently pinned elan installer per supported runner architecture.</summary>
internal sealed record ElanInstaller(string Name, string Sha256)
{
    const string Release = "https://github.com/leanprover/elan/releases/download/v4.2.4/";
    internal static readonly TimeSpan DownloadTimeout = TimeSpan.FromSeconds(150);
    internal static readonly TimeSpan RetryDelay = TimeSpan.FromSeconds(30);
    internal static readonly TimeSpan ToolTimeout = TimeSpan.FromMinutes(3);

    internal static ElanInstaller ForRuntime(string runtime) => runtime switch
    {
        "linux-x64" => new("elan-x86_64-unknown-linux-gnu.tar.gz",
            "42b94d4244e8353142c456ec0e4ca6528fd898a6c604d4059f494e706e431f63"),
        "linux-arm64" => new("elan-aarch64-unknown-linux-gnu.tar.gz",
            "05febd124d84ebf994b2e7479922a5650b1e950c17ae3bd1ddd776b65bb72bf9"),
        "win-x64" => new("elan-x86_64-pc-windows-msvc.zip",
            "fad2e980a191c15884cc1d80d170ffc5fa84f3774541020145b66d1a644c6111"),
        "osx-arm64" => new("elan-aarch64-apple-darwin.tar.gz",
            "7ad829861392c718dfebde3a83b5c8508df47be02af68894b094b0b3952616e5"),
        _ => throw new PlatformNotSupportedException("No pinned elan installer for " + runtime)
    };

    /// <summary>Retry a failed transfer once. A digest mismatch always fails the installation.</summary>
    internal async Task<byte[]> Download(HttpClient client, Func<TimeSpan, Task> delay)
    {
        try { return await client.GetByteArrayAsync(Release + Name); }
        catch (Exception error) when (error is HttpRequestException or TaskCanceledException)
        {
            Console.WriteLine("Retrying the elan download.");
            await delay(RetryDelay);
            return await client.GetByteArrayAsync(Release + Name);
        }
    }

    /// <summary>Write only the requested installer to the private staging directory.</summary>
    internal string Extract(byte[] bytes, string directory)
    {
        if (Convert.ToHexStringLower(SHA256.HashData(bytes)) != Sha256)
            throw new InvalidDataException("Unexpected elan installer digest.");
        using var source = new MemoryStream(bytes, writable: false);
        if (Name.EndsWith(".zip", StringComparison.Ordinal))
        {
            using var zip = new ZipArchive(source, ZipArchiveMode.Read);
            var entry = zip.GetEntry("elan-init.exe") ?? throw new InvalidDataException("Missing elan-init.exe.");
            var path = Path.Combine(directory, "elan-init.exe");
            entry.ExtractToFile(path);
            return path;
        }
        using var gzip = new GZipStream(source, CompressionMode.Decompress);
        using var tar = new TarReader(gzip);
        while (tar.GetNextEntry() is { } entry)
        {
            if (entry.Name is not ("elan-init" or "./elan-init")) continue;
            if (entry.EntryType is not (TarEntryType.RegularFile or TarEntryType.V7RegularFile))
                throw new InvalidDataException("Expected an ordinary elan installer file.");
            var path = Path.Combine(directory, "elan-init");
            entry.ExtractToFile(path, overwrite: false);
            if (!OperatingSystem.IsWindows())
                File.SetUnixFileMode(path, UnixFileMode.UserRead | UnixFileMode.UserExecute);
            return path;
        }
        throw new InvalidDataException("Missing elan-init.");
    }

    internal static string Executable(string home, string name) =>
        Path.Combine(home, "bin", OperatingSystem.IsWindows() ? name + ".exe" : name);

    /// <summary>Start a tool without a command interpreter and bound the lifetime of its child processes.</summary>
    internal static async Task<string> Run(string file, string[] arguments, CancellationToken cancellation)
    {
        var start = new ProcessStartInfo(file) { UseShellExecute = false, RedirectStandardOutput = true };
        foreach (var argument in arguments) start.ArgumentList.Add(argument);
        using var process = Process.Start(start) ?? throw new IOException("Could not start " + file);
        var stdout = process.StandardOutput.ReadToEndAsync(cancellation);
        try
        {
            await process.WaitForExitAsync(cancellation);
            var text = (await stdout).TrimEnd();
            Console.WriteLine(text);
            if (process.ExitCode != 0)
                throw new InvalidOperationException($"{file} exited with code {process.ExitCode}.");
            return text;
        }
        catch (OperationCanceledException)
        {
            if (!process.HasExited) process.Kill(entireProcessTree: true);
            await process.WaitForExitAsync(CancellationToken.None);
            throw;
        }
    }

    internal async Task Install(string home)
    {
        using var client = new HttpClient { Timeout = DownloadTimeout, MaxResponseContentBufferSize = 16 << 20 };
        var bytes = await Download(client, Task.Delay);
        var directory = Directory.CreateTempSubdirectory("leancil-elan-");
        try
        {
            var installer = Extract(bytes, directory.FullName);
            using var timeout = new CancellationTokenSource(ToolTimeout);
            await Run(installer, ["-y", "--default-toolchain", "none", "--no-modify-path"], timeout.Token);
            await Run(Executable(home, "elan"), ["--version"], timeout.Token);
        }
        finally
        {
            directory.Delete(recursive: true);
        }
    }

    /// <summary>Both Lean and Lake must work within the same time budget on a successful attempt.</summary>
    internal static async Task Check(string home, bool retry, Func<TimeSpan, Task> delay,
        Func<string, string[], CancellationToken, Task<string>> run)
    {
        for (var attempt = 0; ; attempt++)
        {
            using var timeout = new CancellationTokenSource(ToolTimeout);
            try
            {
                await run(Executable(home, "lean"), ["--version"], timeout.Token);
                await run(Executable(home, "lake"), ["--version"], timeout.Token);
                return;
            }
            catch (Exception error) when (retry && attempt == 0 &&
                error is InvalidOperationException or OperationCanceledException)
            {
                Console.WriteLine("Retrying the Lean toolchain installation.");
                await delay(RetryDelay);
            }
        }
    }
}
