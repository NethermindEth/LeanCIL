using System.Formats.Tar;
using System.IO.Compression;
using System.Runtime.InteropServices;
using System.Security.Cryptography;

/// <summary>Transfer the single Linux toolchain selected by the checkout, including its elan launchers.</summary>
internal static class ToolchainArchive
{
    internal const string Name = "lean-toolchain.tar.zst";

    internal static string Digest(string path)
    {
        using var stream = File.OpenRead(path);
        return Convert.ToHexStringLower(SHA256.HashData(stream));
    }

    // Linux statx exposes the stable device and inode pair needed to preserve hard links.
    [StructLayout(LayoutKind.Explicit, Size = 256)]
    struct FileIdentity
    {
        [FieldOffset(0)] public uint Mask;
        [FieldOffset(16)] public uint Links;
        [FieldOffset(32)] public ulong Inode;
        [FieldOffset(136)] public ulong Device;
    }

    [DllImport("libc", EntryPoint = "statx", SetLastError = true)]
    static extern int Stat(int directory, string path, int flags, uint mask, out FileIdentity identity);

    static void WriteInstallation(TarWriter writer, string home, string prefix)
    {
        Dictionary<(ulong Device, ulong Inode), string> links = [];
        void Write(string path)
        {
            string name = ".elan/" + Path.GetRelativePath(home, path).Replace('\\', '/');
            var attributes = File.GetAttributes(path);
            if (attributes.HasFlag(FileAttributes.ReparsePoint))
            {
                var target = new FileInfo(path).LinkTarget;
                if (target is null || Path.IsPathRooted(target) ||
                    Path.GetRelativePath(home, Path.GetFullPath(target, Path.GetDirectoryName(path)!))
                        .StartsWith("..", StringComparison.Ordinal))
                    throw new InvalidDataException("Unexpected toolchain symlink: " + name);
                writer.WriteEntry(new PaxTarEntry(TarEntryType.SymbolicLink, name) { LinkName = target });
                return;
            }
            if (attributes.HasFlag(FileAttributes.Directory))
            {
                writer.WriteEntry(path, name);
                foreach (var entry in Directory.EnumerateFileSystemEntries(path).Order(StringComparer.Ordinal))
                    Write(entry);
                return;
            }
            if (OperatingSystem.IsLinux())
            {
                const int currentDirectory = -100, noFollow = 0x100;
                const uint linkCountAndInode = 0x104;
                if (Stat(currentDirectory, path, noFollow, linkCountAndInode, out var info) != 0 ||
                    (info.Mask & linkCountAndInode) != linkCountAndInode)
                    throw new IOException("Could not identify toolchain file: " + name);
                var key = (info.Device, info.Inode);
                if (info.Links > 1 && !links.TryAdd(key, name))
                {
                    writer.WriteEntry(new PaxTarEntry(TarEntryType.HardLink, name) { LinkName = links[key] });
                    return;
                }
            }
            writer.WriteEntry(path, name);
        }
        Write(Path.Combine(home, "bin"));
        Write(Path.Combine(home, "settings.toml"));
        Write(prefix);
    }

    static void CheckInstallation(string home, string prefix)
    {
        var toolchains = Path.Combine(home, "toolchains");
        if (Path.GetDirectoryName(prefix) != toolchains ||
            new[] { home, Path.Combine(home, "bin"), toolchains, prefix }.Any(path =>
                !Directory.Exists(path) || File.GetAttributes(path).HasFlag(FileAttributes.ReparsePoint)))
            throw new InvalidDataException("Expected an installed toolchain under the elan home.");
        var checker = Path.Combine(prefix, "bin", "leanchecker");
        const UnixFileMode executable =
            UnixFileMode.UserExecute | UnixFileMode.GroupExecute | UnixFileMode.OtherExecute;
        if (!File.Exists(checker) || !OperatingSystem.IsWindows() && (File.GetUnixFileMode(checker) & executable) == 0)
            throw new InvalidDataException("Expected an executable leanchecker.");
        foreach (var name in new[] { "settings.toml", "bin/elan", "bin/lean", "bin/lake" })
            if (!File.Exists(Path.Combine(home, name)))
                throw new InvalidDataException("Missing " + name + " from the toolchain.");
    }

    /// <summary>Pack only the selected installation. Publish its digest after the frame is complete.</summary>
    internal static string Pack(string home, string prefix, string archive)
    {
        home = Path.TrimEndingDirectorySeparator(Path.GetFullPath(home));
        prefix = Path.TrimEndingDirectorySeparator(Path.GetFullPath(prefix));
        CheckInstallation(home, prefix);
        var options = new ZstandardCompressionOptions { Quality = 4, AppendChecksum = true };
        var output = new FileStream(archive, FileMode.CreateNew, FileAccess.Write, FileShare.None);
        try
        {
            using (output)
            using (var stream = new ZstandardStream(output, options))
            using (var writer = new TarWriter(stream, TarEntryFormat.Pax))
                WriteInstallation(writer, home, prefix);
            return Digest(archive);
        }
        catch
        {
            File.Delete(archive);
            throw;
        }
    }

    /// <summary>Authenticate the pin and archive before extracting into a fresh staging directory.</summary>
    internal static void Restore(string archive, string pin, string digest, string pinDigest, string home)
    {
        if (Digest(pin) != pinDigest || Digest(archive) != digest)
            throw new InvalidDataException("Unexpected Lean toolchain archive or checkout pin.");
        var stage = Directory.CreateDirectory(home + ".restore-" + Guid.NewGuid().ToString("N"));
        try
        {
            using var input = File.OpenRead(archive);
            using var stream = new ZstandardStream(input, CompressionMode.Decompress, leaveOpen: true);
            TarFile.ExtractToDirectory(stream, stage.FullName, overwriteFiles: false);
            // TarFile stops after the first end block. Drain the frame and require complete zero padding.
            const int blockSize = 512;
            Span<byte> block = stackalloc byte[blockSize];
            stream.ReadExactly(block);
            while (!block.ContainsAnyExcept((byte)0))
            {
                int read = stream.ReadAtLeast(block, blockSize, throwOnEndOfStream: false);
                if (read == 0 && input.Position == input.Length)
                {
                    var installation = Path.Combine(stage.FullName, ".elan");
                    var prefix = Directory.GetDirectories(Path.Combine(installation, "toolchains")).Single();
                    CheckInstallation(installation, prefix);
                    Directory.Move(installation, home);
                    return;
                }
                if (read != blockSize) break;
            }
            throw new InvalidDataException("Unexpected data at the end of the toolchain archive.");
        }
        finally
        {
            stage.Delete(recursive: true);
        }
    }
}
