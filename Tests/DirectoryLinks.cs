using System.Runtime.InteropServices;
using System.Text;
using Microsoft.Win32.SafeHandles;

partial class Program
{
    /// <summary>Creates a directory link even when the target does not exist yet.</summary>
    static bool TryLinkDirectory(string link, string target)
    {
        try { Directory.CreateSymbolicLink(link, target); return true; }
        catch (Exception error) when (error is IOException or UnauthorizedAccessException) { }
        return OperatingSystem.IsWindows() && TryJunction(link, target);
    }

    /// <summary>A Windows junction needs no permission to create symbolic links.</summary>
    static bool TryJunction(string link, string target)
    {
        const uint write = 0x40000000, openReparsePoint = 0x00200000, setReparsePoint = 0x000900a4;
        var data = MountPoint(Path.GetFullPath(target));
        string path = Win32Path(link);
        if (!CreateDirectoryW(path, 0)) return false;
        bool linked = false;
        try
        {
            using var directory = CreateFileW(path, write, ShareAll, 0, OpenExisting,
                BackupSemantics | openReparsePoint, 0);
            linked = !directory.IsInvalid &&
                DeviceIoControl(directory, setReparsePoint, data, data.Length, 0, 0, out _, 0);
            return linked;
        }
        finally
        {
            if (!linked) Directory.Delete(link);
        }
    }

    // REPARSE_DATA_BUFFER stores two UTF-16 names. Offsets count bytes and lengths omit the terminating nulls.
    static byte[] MountPoint(string target)
    {
        const uint mountPointTag = 0xa0000003;
        const int nameFields = 4 * sizeof(ushort);
        byte[] substitute = Encoding.Unicode.GetBytes(@"\??\" + Win32Path(target)[4..]);
        byte[] display = Encoding.Unicode.GetBytes(target);
        int displayOffset = substitute.Length + sizeof(char);
        using var bytes = new MemoryStream();
        using var writer = new BinaryWriter(bytes);
        writer.Write(mountPointTag);
        writer.Write(checked((ushort)(nameFields + displayOffset + display.Length + sizeof(char))));
        writer.Write((ushort)0);
        writer.Write((ushort)0);
        writer.Write((ushort)substitute.Length);
        writer.Write((ushort)displayOffset);
        writer.Write((ushort)display.Length);
        writer.Write(substitute);
        writer.Write((ushort)0);
        writer.Write(display);
        writer.Write((ushort)0);
        return bytes.ToArray();
    }

    [DllImport("kernel32", CharSet = CharSet.Unicode, ExactSpelling = true)]
    static extern bool CreateDirectoryW(string path, nint securityAttributes);

    [DllImport("kernel32")]
    static extern bool DeviceIoControl(SafeFileHandle directory, uint code, byte[] input, int size,
        nint output, int outputSize, out uint returned, nint overlapped);
}
