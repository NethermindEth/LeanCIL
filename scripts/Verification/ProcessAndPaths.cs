using System.Buffers;
using System.Collections.Concurrent;
using System.Diagnostics;
using System.Runtime.InteropServices;
using System.Security.Cryptography;
using System.Text;
using System.Text.Json;
using System.Text.RegularExpressions;

// Process execution, Lean environment validation, path resolution and hashing.
partial class Program : IDisposable
{
    const string EnforceStyle = "-p:EnforceCodeStyleInBuild=true";
    const string GenerateDocumentation = "-p:GenerateDocumentationFile=true";
    const string RejectUnusedImports = "-p:WarningsAsErrors=IDE0005";

    static string[] FixtureCommand(string script, string[] arguments, bool prepared)
    {
        string[] buildArguments = prepared
            ? ["-c", "Release", "--no-build", EnforceStyle, GenerateDocumentation]
            : ["-c", "Release", EnforceStyle, GenerateDocumentation, RejectUnusedImports];
        return ["dotnet", "run", "--file", script, .. buildArguments, "--", .. arguments];
    }

    // A parent build can be reused only while its sources and complete output still match.
    static string ExtractorBuildIdentity()
    {
        if (!File.Exists(ExtractorPath)) return "";
        var inputs = CommonInputs();
        var files = new List<(string Name, string Path)>();
        foreach (var path in Directory.EnumerateFiles(Root))
            files.Add(("root:" + Path.GetFileName(path), path));
        foreach (var path in Directory.EnumerateFiles(At("Extractor"), "*", SearchOption.AllDirectories))
        {
            var relative = Path.GetRelativePath(Root, path).Replace('\\', '/');
            if (!inputs.ContainsKey(relative) && !relative.Split('/').Any(part => part is "bin" or "obj"))
                files.Add((relative, path));
        }
        foreach (var path in Directory.EnumerateFiles(Path.GetDirectoryName(ExtractorPath)!, "*",
                     SearchOption.AllDirectories))
            files.Add(("output:" + Path.GetRelativePath(Root, path), path));
        foreach (var (name, digest) in HashFiles(files))
            inputs.Add(name, digest);
        return ContentKey(Root + JsonSerializer.Serialize(inputs));
    }

    static bool PreparedExtractorMatches()
    {
        var prepared = Environment.GetEnvironmentVariable(ExtractorBuildEnvironment);
        return !string.IsNullOrEmpty(prepared) && prepared == ExtractorBuildIdentity();
    }

    void EnsureExtractorBuilt()
    {
        if (extractorBuilt) return;
        if (!PreparedExtractorMatches())
            Run(["dotnet", "build", "Extractor", "-c", "Release",
                "-p:EnforceCodeStyleInBuild=true", "-p:GenerateDocumentationFile=true"]);
        extractorBuilt = true;
    }
    int extractionCacheHits;
    int proofCacheHits;
    int supportCacheHits;
    int deepCacheHits;
    SortedDictionary<string, string>? certifiedModules;

    byte[]? receiptKey;
    readonly HashSet<string> preparedSupport = new(StringComparer.Ordinal);
    string? verificationPolicy;
    string VerificationPolicy => verificationPolicy ??= Sha(typeof(Program).Assembly.Location);
    readonly Dictionary<string, SortedDictionary<string, string>> supportSourceKeys = new(StringComparer.Ordinal);

    bool forceFullVerification { get; init; }
    sealed record FullImportResult(string Theorem, string Audit, PublishedImport[] Imports,
        DeploymentDependency[] Dependencies);
    Func<string, string, string, string, FullImportResult>? fullImportAudit { get; set; }
    readonly AsyncLocal<bool> referenceOnlyContext = new();
    bool referenceOnlyAuthoring { get => referenceOnlyContext.Value; set => referenceOnlyContext.Value = value; }
    bool UseSuccessCache => !referenceOnlyAuthoring && !freshProofs && !freshLibrary &&
        !string.Equals(Environment.GetEnvironmentVariable("LEANCIL_DISABLE_SUCCESS_CACHE"), "true", StringComparison.OrdinalIgnoreCase);


    (string Release, Task<string> Prefix)? toolchainQuery;

    static string QueryToolchain() => Run(["lean", "--print-prefix"]).Trim();

    /// <summary>The release that selects the toolchain, or an empty string when its file is missing.</summary>
    static string SelectedRelease() => File.Exists(At("lean-toolchain")) ? File.ReadAllText(At("lean-toolchain")) : "";

    /// <summary>
    /// Starts the query behind <see cref="Toolchain"/>, whose first reader receives its answer or its failure.
    /// </summary>
    void StartToolchainQuery()
    {
        if (resolvedToolchain is null) toolchainQuery ??= (SelectedRelease(), Task.Run(QueryToolchain));
    }

    /// <summary>Waits until no started toolchain query is running, whatever its result.</summary>
    void AwaitToolchainQuery()
    {
        if (toolchainQuery is { } query) Task.WaitAny(query.Prefix);
    }

    string Toolchain => resolvedToolchain ??= ResolveToolchain();

    string ResolveToolchain()
    {
        AwaitToolchainQuery();
        // A failed answer is given once, so a program that verifies again asks again.
        var started = toolchainQuery;
        toolchainQuery = null;
        // An answer given for another release than the selected one names the wrong toolchain.
        return started is { } query && query.Release == SelectedRelease()
            ? query.Prefix.GetAwaiter().GetResult() : QueryToolchain();
    }
    SortedDictionary<string, string>? libraryInputs;

    static string At(string path) => Path.Combine(Root, path);

    // Only the file-based harness has a terminating exception reporter.
    static partial void TrackScratch(string path);
    static partial void ForgetScratch(string path);

    /// <summary>A private working directory, owned from creation through any setup writes.</summary>
    static string CreateScratch(string prefix, string? parent = null, Action<string>? prepare = null)
    {
        var path = Path.Combine(parent ?? Path.GetTempPath(), prefix + Guid.NewGuid().ToString("N"));
        var directory = Directory.CreateDirectory(path).FullName;
        try
        {
            TrackScratch(directory);
            prepare?.Invoke(directory);
            return directory;
        }
        catch
        {
            // Keep the setup error. The fixture reporter can retry a locked directory at exit.
            try { DeleteScratch(directory); }
            catch (Exception error) when (error is IOException or UnauthorizedAccessException) { }
            throw;
        }
    }

    /// <summary>A private sibling for atomic publication. A rename needs the path to be absent.</summary>
    static string ScratchBeside(string destination)
    {
        var full = Path.TrimEndingDirectorySeparator(Path.GetFullPath(destination));
        var staging = full + "." + Guid.NewGuid().ToString("N");
        TrackScratch(staging);
        return staging;
    }

    static void DeleteScratch(string directory)
    {
        if (Directory.Exists(directory)) Directory.Delete(directory, recursive: true);
        ForgetScratch(directory);
    }

    /// <summary>Links one path may expand through before it is taken for a cycle, the bound POSIX sets.</summary>
    const int MaximumPathLinks = 40;

    /// <summary>
    /// The absolute location `path` names, with every symbolic link and junction among its existing components
    /// followed, the last one included; the components below the deepest existing one follow as spelled. A `..`
    /// names the parent of the location reached so far, as POSIX reads it, so a link before it is followed first.
    /// </summary>
    internal static string ResolvedPath(string path) => ResolvedPath(path, null);

    /// <summary>
    /// `ResolvedPath` for one pass over many paths that share directories. `plain` holds the directories the pass
    /// found to exist and not to be links; a set must not outlive its pass, since a directory can become a link.
    /// </summary>
    internal static string ResolvedPath(string path, HashSet<string>? plain)
    {
        char[] separators = [Path.DirectorySeparatorChar, Path.AltDirectorySeparatorChar];
        var full = AbsolutePath(path);
        var resolved = Path.GetPathRoot(full)!;
        // The components still to resolve, the next one on top.
        var pending = new Stack<string>(full[resolved.Length..]
            .Split(separators, StringSplitOptions.RemoveEmptyEntries).Reverse());
        var links = 0;
        while (pending.TryPop(out var component))
        {
            if (component == ".") continue;
            if (component == "..")
            {
                resolved = Path.GetDirectoryName(resolved) ?? resolved;
                continue;
            }
            var next = Path.Join(resolved, component);
            if (plain?.Contains(next) == true)
            {
                resolved = next;
                continue;
            }
            var directory = new DirectoryInfo(next);
            if (directory.Exists && (directory.Attributes & FileAttributes.ReparsePoint) == 0)
            {
                plain?.Add(next);
                resolved = next;
                continue;
            }
            // A dangling link is still a link: where it points is where a write through it lands.
            if (new FileInfo(next).LinkTarget is { } target)
            {
                if (++links > MaximumPathLinks)
                    throw new InvalidDataException($"Path expands through more than {MaximumPathLinks} links: {path}");
                var targetRoot = Path.GetPathRoot(target);
                if (!string.IsNullOrEmpty(targetRoot))
                    resolved = Path.GetPathRoot(Path.GetFullPath(targetRoot, resolved))!;
                foreach (var part in target[(targetRoot?.Length ?? 0)..]
                    .Split(separators, StringSplitOptions.RemoveEmptyEntries).Reverse())
                    pending.Push(part);
            }
            else if (Directory.Exists(next) || File.Exists(next)) resolved = next;
            else return Path.GetFullPath(Path.Join([next, .. pending]));
        }
        return resolved;
    }

    /// <summary>
    /// `path` made absolute against the working directory with its `.` and `..` components kept, which
    /// Path.GetFullPath would remove before any link is followed.
    /// </summary>
    static string AbsolutePath(string path)
    {
        var absolute = Path.IsPathFullyQualified(path) ? path
            : Path.IsPathRooted(path) ? Path.GetFullPath(path) : Path.Join(Environment.CurrentDirectory, path);
        return Path.DirectorySeparatorChar == '\\' ? absolute.Replace('/', '\\') : absolute;
    }

    /// <summary>
    /// `path` relative to `root` once both are resolved through their links, or null when it lies outside `root`:
    /// two spellings of one location agree, and a link cannot carry a path out of `root` unnoticed. Windows reads
    /// `..` before following links and POSIX after, so a path the two readings place apart is refused.
    /// </summary>
    internal static string? ResolvedRelativePath(string root, string path, HashSet<string>? plain = null)
    {
        var relative = RelativeBelow(ResolvedPath(root, plain), ResolvedPath(path, plain));
        if (relative is null || !PathNames(root).Contains("..") && !PathNames(path).Contains("..")) return relative;
        return RelativeBelow(ResolvedPath(Path.GetFullPath(root), plain),
            ResolvedPath(Path.GetFullPath(path), plain)) == relative ? relative : null;
    }

    /// <summary>
    /// `path` relative to `root`, or null when it lies outside; both are taken as already resolved. Two names
    /// differing only in case are one entry exactly where the directory holding them is known to ignore case.
    /// </summary>
    internal static string? RelativeBelow(string root, string path) => RelativeBelow(root, path, NameCaseIn);

    /// <summary>
    /// `path` relative to `root` (`.` when they are equal), or null when it lies outside; both are full paths
    /// without `.` or `..` components. `nameCaseIn` gives the rule by which a directory matches entry names, and a
    /// name differing only in case where that rule is unknown matches only when `unknownMatches` is set.
    /// </summary>
    internal static string? RelativeBelow(string root, string path, Func<string, NameCase> nameCaseIn,
        bool unknownMatches = false)
    {
        var rootPrefix = Path.GetPathRoot(root) ?? "";
        // Drive letters and server names match ignoring case on every volume.
        if (!string.Equals(rootPrefix, Path.GetPathRoot(path), StringComparison.OrdinalIgnoreCase)) return null;
        var rootNames = PathNames(root[rootPrefix.Length..]);
        var pathNames = PathNames(path[rootPrefix.Length..]);
        if (pathNames.Length < rootNames.Length) return null;
        var directory = rootPrefix;
        for (var index = 0; index < rootNames.Length; index++)
        {
            var (expected, actual) = (rootNames[index], pathNames[index]);
            if (expected != actual)
            {
                if (!string.Equals(expected, actual, StringComparison.OrdinalIgnoreCase)) return null;
                var rule = nameCaseIn(directory);
                if (rule is NameCase.Sensitive || rule is NameCase.Unknown && !unknownMatches) return null;
            }
            directory = Path.Join(directory, expected);
        }
        return pathNames.Length == rootNames.Length ? "."
            : string.Join(Path.DirectorySeparatorChar, pathNames[rootNames.Length..]);
    }

    /// <summary>The names of the directories and file below a path's root, in order.</summary>
    static string[] PathNames(string belowRoot) => belowRoot.Split(
        [Path.DirectorySeparatorChar, Path.AltDirectorySeparatorChar], StringSplitOptions.RemoveEmptyEntries);

    /// <summary>
    /// Whether `path` is `root` or lies below it once links in both are followed, matching a name in another case
    /// only where the directory holding it is known to ignore case.
    /// </summary>
    internal static bool Inside(string root, string path) => ResolvedRelativePath(root, path) is not null;

    /// <summary>
    /// Whether two paths name one location once links are followed, matching a name in another case only where the
    /// directory holding it is known to ignore case.
    /// </summary>
    internal static bool SameLocation(string first, string second) => ResolvedRelativePath(first, second) == ".";

    /// <summary>
    /// How a directory matches the names of its entries: telling case apart, ignoring it, or unknown where neither
    /// the operating system nor the directory's entries tell.
    /// </summary>
    internal enum NameCase { Sensitive, Insensitive, Unknown }

    // Answers for directories that existed when asked; an unknown rule is asked again.
    static readonly ConcurrentDictionary<string, NameCase> nameCases = new(StringComparer.Ordinal);

    /// <summary>
    /// The rule by which `directory` matches entry names. A directory that does not exist yet takes the rule of its
    /// nearest existing ancestor, where it would be created; the operating system is asked first, and the
    /// directory's entries are read where it gives no answer.
    /// </summary>
    internal static NameCase NameCaseIn(string directory)
    {
        string? existing = Path.GetFullPath(directory);
        while (existing is not null && !Directory.Exists(existing)) existing = Path.GetDirectoryName(existing);
        if (existing is null) return NameCase.Unknown;
        if (nameCases.TryGetValue(existing, out var known)) return known;
        var rule = QueriedNameCase(existing) ?? EntryNameCase(existing);
        if (rule is not NameCase.Unknown) nameCases.TryAdd(existing, rule);
        return rule;
    }

    /// <summary>
    /// The rule the operating system reports for an existing directory, or null where it reports none that decides
    /// it: the volume's case sensitivity on macOS, the case-sensitive flag of a Windows directory, and the
    /// case-folding flag of a Linux directory.
    /// </summary>
    internal static NameCase? QueriedNameCase(string directory)
    {
        if (OperatingSystem.IsMacOS())
            return pathconf(directory, CaseSensitivePathSetting) switch
            {
                1 => NameCase.Sensitive, 0 => NameCase.Insensitive, _ => null
            };
        if (OperatingSystem.IsWindows())
        {
            using var handle = CreateFileW(Win32Path(directory), ReadAttributesAccess, ShareAll, 0, OpenExisting,
                BackupSemantics, 0);
            // A directory without the flag can still sit on a volume that tells case apart, such as a share.
            return !handle.IsInvalid && GetFileInformationByHandleEx(handle, FileCaseSensitiveInfo, out var flags,
                sizeof(uint)) && (flags & CaseSensitiveDirectoryFlag) != 0 ? NameCase.Sensitive : null;
        }
        if (OperatingSystem.IsLinux())
        {
            var descriptor = open(directory, ReadOnlyCloseOnExec);
            if (descriptor < 0) return null;
            try
            {
                // Without the flag the volume may still ignore case, as a FAT or SMB mount does.
                return ioctl(descriptor, GetFlagsRequest, out var flags) == 0 && (flags & CaseFoldFlag) != 0
                    ? NameCase.Insensitive : null;
            }
            finally { close(descriptor); }
        }
        return null;
    }

    /// <summary>`_PC_CASE_SENSITIVE`: 1 where the volume holding a path tells case apart, 0 where not.</summary>
    const int CaseSensitivePathSetting = 11;
    const uint ReadAttributesAccess = 0x80, ShareAll = 7, OpenExisting = 3, BackupSemantics = 0x02000000;
    /// <summary>`FileCaseSensitiveInfo` and its `FILE_CS_FLAG_CASE_SENSITIVE_DIR` bit.</summary>
    const int FileCaseSensitiveInfo = 23;
    const uint CaseSensitiveDirectoryFlag = 1;
    /// <summary>`O_RDONLY | O_CLOEXEC`, `FS_IOC_GETFLAGS` and its `FS_CASEFOLD_FL` bit on Linux.</summary>
    const int ReadOnlyCloseOnExec = 0x80000, CaseFoldFlag = 0x40000000;
    const nuint GetFlagsRequest = 0x80086601;

    [DllImport("libc", CharSet = CharSet.Ansi, SetLastError = true)]
    static extern nint pathconf(string path, int name);

    [DllImport("kernel32", CharSet = CharSet.Unicode, SetLastError = true)]
    static extern Microsoft.Win32.SafeHandles.SafeFileHandle CreateFileW(string fileName, uint access, uint share,
        nint securityAttributes, uint disposition, uint flags, nint template);

    [DllImport("kernel32", SetLastError = true)]
    static extern bool GetFileInformationByHandleEx(Microsoft.Win32.SafeHandles.SafeFileHandle file,
        int informationClass, out uint information, uint size);

    [DllImport("libc", CharSet = CharSet.Ansi, SetLastError = true)]
    static extern int open(string path, int flags);

    [DllImport("libc", SetLastError = true)]
    static extern int ioctl(int descriptor, nuint request, out int flags);

    [DllImport("libc")]
    static extern int close(int descriptor);

    /// <summary>
    /// The rule shown by the entries of an existing directory: the case-flipped name of an entry finds it only
    /// where case is ignored. Entries whose flipped name is itself listed are passed over, a finding is confirmed
    /// by listing the directory again, and Unknown is returned when no entry decides it.
    /// </summary>
    internal static NameCase EntryNameCase(string directory)
    {
        if (EntryNames(directory) is not { } names) return NameCase.Unknown;
        foreach (var name in names)
        {
            var flipped = FlippedAsciiCase(name);
            if (flipped == name || names.Contains(flipped)) continue;
            var found = File.Exists(Path.Join(directory, flipped)) || Directory.Exists(Path.Join(directory, flipped));
            // The listing must still hold the entry and not its flipped name, or it changed while being read.
            if (EntryNames(directory) is not { } again || !again.Contains(name) || again.Contains(flipped)) continue;
            return found ? NameCase.Insensitive : NameCase.Sensitive;
        }
        return NameCase.Unknown;
    }

    /// <summary>The names of a directory's entries other than links as listed, or null when unreadable.</summary>
    static HashSet<string>? EntryNames(string directory)
    {
        // Links are skipped: whether a flipped name exists must not depend on where a link points.
        try
        {
            return new DirectoryInfo(directory).EnumerateFileSystemInfos()
                .Where(entry => (entry.Attributes & FileAttributes.ReparsePoint) == 0)
                .Select(entry => entry.Name).ToHashSet(StringComparer.Ordinal);
        }
        catch (Exception error) when (error is IOException or UnauthorizedAccessException) { return null; }
    }

    /// <summary>`name` with each ASCII letter in the other case.</summary>
    static string FlippedAsciiCase(string name) => string.Create(name.Length, name, (flipped, source) =>
    {
        for (var index = 0; index < source.Length; index++)
            flipped[index] = char.IsAsciiLetterLower(source[index]) ? char.ToUpperInvariant(source[index])
                : char.IsAsciiLetterUpper(source[index]) ? char.ToLowerInvariant(source[index]) : source[index];
    });

    /// <summary>
    /// Equality of full paths without `.` or `..` components, matching a name in another case where the directory
    /// holding it ignores case and, when `unknownMatches` is set, where its rule is unknown. Every spelling that
    /// differs only in case has one hash code, so hashed sets and groupings stay exact.
    /// </summary>
    internal sealed class LocationEquality(Func<string, NameCase> nameCaseIn, bool unknownMatches)
        : IEqualityComparer<string>
    {
        public bool Equals(string? first, string? second) => first is null || second is null ? first == second
            : RelativeBelow(first, second, nameCaseIn, unknownMatches) == ".";

        public int GetHashCode(string path)
        {
            var hash = new HashCode();
            hash.Add(Path.GetPathRoot(path) ?? "", StringComparer.OrdinalIgnoreCase);
            foreach (var name in PathNames(path[(Path.GetPathRoot(path) ?? "").Length..]))
                hash.Add(name, StringComparer.OrdinalIgnoreCase);
            return hash.ToHashCode();
        }
    }

    /// <summary>Equality of resolved paths known to name one location, for checks that require it.</summary>
    internal static readonly LocationEquality LocationComparer = new(NameCaseIn, unknownMatches: false);

    /// <summary>
    /// Equality of resolved paths that may name one location, for checks that keep outputs apart: two spellings
    /// differing only in case collide unless the directory holding them is known to tell case apart.
    /// </summary>
    internal static readonly LocationEquality CollidingLocationComparer = new(NameCaseIn, unknownMatches: true);

    /// <summary>Deletes a tree that may hold git objects, which git marks read-only and Windows refuses to delete.</summary>
    static void DeleteTree(string directory)
    {
        EnumerationOptions ownFiles = new() { RecurseSubdirectories = true, AttributesToSkip = FileAttributes.ReparsePoint };
        foreach (var file in Directory.EnumerateFiles(directory, "*", ownFiles))
            File.SetAttributes(file, FileAttributes.Normal);
        Directory.Delete(directory, recursive: true);
    }

    /// <summary>
    /// The lowercase hexadecimal SHA-256 of a file's current bytes, without holding them all in memory.
    /// </summary>
    internal static string Sha(string path)
    {
        const int bufferSize = 64 * 1024;
        using var file = File.OpenHandle(path, FileMode.Open, FileAccess.Read, FileShare.Read);
        var length = RandomAccess.GetLength(file);
        if (length > Array.MaxLength) throw new IOException("The file is too long to read.");
        using var hash = IncrementalHash.CreateHash(HashAlgorithmName.SHA256);
        var buffer = ArrayPool<byte>.Shared.Rent(bufferSize);
        try
        {
            // A positive initial length bounds the read; premature EOF must fail.
            var offset = 0L;
            while (length == 0 || offset < length)
            {
                var count = length == 0 ? bufferSize : (int)Math.Min(bufferSize, length - offset);
                var read = RandomAccess.Read(file, buffer.AsSpan(0, count), offset);
                if (read == 0)
                {
                    if (length != 0) throw new EndOfStreamException();
                    break;
                }
                hash.AppendData(buffer, 0, read);
                offset += read;
            }
            return Convert.ToHexStringLower(hash.GetHashAndReset());
        }
        finally { ArrayPool<byte>.Shared.Return(buffer); }
    }


    static readonly JsonSerializerOptions Json = new() { WriteIndented = true };

    sealed class ProgressSummary(string label)
    {
        readonly object gate = new();
        string latest = "";
        int pending;

        public void Add(string line, TextWriter writer)
        {
            if (string.IsNullOrWhiteSpace(line)) return;
            lock (gate)
            {
                if (line.StartsWith("PASS ", StringComparison.Ordinal) || line.StartsWith("All ", StringComparison.Ordinal))
                    writer.WriteLine(line);
                else
                {
                    // Lake prints axiom details after its completed-target line.
                    // Keep the target count or proof phase as the summary instead.
                    if (latest.Length == 0 || (!line.StartsWith("info: ", StringComparison.Ordinal) &&
                        !line.Contains("depends on axioms:", StringComparison.Ordinal)))
                        latest = line.Length > 200 ? line[..200] + "…" : line;
                    pending++;
                }
            }
        }

        public void Report()
        {
            lock (gate)
            {
                if (pending == 0) return;
                Console.WriteLine($"PROGRESS {label}: {latest} ({pending} output lines since last update)");
                pending = 0;
            }
        }
    }

    /// <summary>The latest `[done/total]` job count that a Lake build printed, for progress lines.</summary>
    sealed partial class JobCount
    {
        string latest = "";

        public void Add(string line)
        {
            if (LakeJob.Match(line) is { Success: true } job)
                Volatile.Write(ref latest, $": {job.Groups[1].Value} of {job.Groups[2].Value} Lake jobs");
        }

        public override string ToString() => Volatile.Read(ref latest);

        [GeneratedRegex(@"\A(?:\S+ )?\[([0-9]+)/([0-9]+)\] ")]
        private static partial Regex LakeJob { get; }
    }

    static async Task<string> CaptureOutput(StreamReader reader, TextWriter writer, ProgressSummary? summary = null,
        TextWriter? transcript = null, JobCount? jobs = null)
    {
        var captured = new StringBuilder();
        var line = new StringBuilder();
        var buffer = new char[4096];
        int count;
        while ((count = await reader.ReadAsync(buffer)) != 0)
        {
            captured.Append(buffer, 0, count);
            if (transcript is not null)
            {
                await transcript.WriteAsync(buffer.AsMemory(0, count));
                await transcript.FlushAsync();
            }
            if (summary is null)
            {
                await writer.WriteAsync(buffer.AsMemory(0, count));
                await writer.FlushAsync();
            }
            if (summary is null && jobs is null) continue;
            for (var i = 0; i < count; i++)
                if (buffer[i] == '\n')
                {
                    var text = line.ToString().TrimEnd('\r');
                    summary?.Add(text, writer);
                    jobs?.Add(text);
                    line.Clear();
                }
                else line.Append(buffer[i]);
        }
        if (summary is not null && line.Length > 0) summary.Add(line.ToString(), writer);
        return captured.ToString();
    }

    /// <summary>Milliseconds between progress lines of one stage on a terminal.</summary>
    const int InteractiveProgressInterval = 10_000;
    /// <summary>Milliseconds between progress lines when stderr is redirected; a shorter stage prints none.</summary>
    const int RedirectedProgressInterval = 20_000;

    /// <summary>
    /// Stderr without stage progress lines, which a run prints for any stage that outlasts an interval:
    /// what remains is the command's own diagnostics.
    /// </summary>
    internal static string WithoutStageProgress(string stderr) => StageProgressLine.Replace(stderr, "");

    [GeneratedRegex(@"^(?:START|PROGRESS|END) [^\n]*(?:\n|\z)", RegexOptions.Multiline)]
    private static partial Regex StageProgressLine { get; }

    static readonly object TraceGate = new();
    // A reused process id must not append to an earlier process's trace, which a reader treats as old.
    static readonly string TraceFile = $"{Environment.ProcessId}-{Guid.NewGuid():N}.jsonl";

    internal static readonly TimeSpan[] InitRetryDelays =
        [TimeSpan.FromMilliseconds(250), TimeSpan.FromMilliseconds(750)];

    /// <summary>
    /// Runs `run`, retrying transient Windows DLL-initialization failures (`0xC0000142`) with bounded backoff.
    /// `beforeRetry` cleans up any partial side effects before each retry.
    /// </summary>
    internal static (int Code, string Output, string Stdout, string Stderr) RunWithInitRetry(
        Func<(int Code, string Output, string Stdout, string Stderr)> run,
        Func<int, string, bool> shouldRetry, Action<TimeSpan> delay, Action? beforeRetry = null)
    {
        var result = run();
        foreach (var wait in InitRetryDelays)
        {
            if (!shouldRetry(result.Code, result.Output)) return result;
            delay(wait);
            beforeRetry?.Invoke();
            result = run();
        }
        return result;
    }

    static bool ShouldRetryInitFailure(string executable, int code, string output) =>
        OperatingSystem.IsWindows() &&
        (ProcessInitFailures.IsExitCode(code) ||
            (ProcessInitFailures.IsLakeExecutable(executable) && code != 0 &&
                ProcessInitFailures.IsLakeLeanInitFailure(output)));

    /// <summary>
    /// Runs `command` and returns its exit code and output. A Lean command that exits 0 after printing an internal
    /// error fails here, unless `internalErrors` is false and the caller attributes them itself. Transient Windows
    /// DLL-initialization exits (`0xC0000142`) are retried after `beforeRetry` cleans up any partial target.
    /// </summary>
    static (int Code, string Output, string Stdout, string Stderr) Execute(IEnumerable<string> command,
        string? cwd = null, string? leanPath = null, bool streamOutput = false, string? progress = null,
        IReadOnlyDictionary<string, string>? environment = null, bool internalErrors = true,
        Action? beforeRetry = null)
    {
        var args = command.ToArray();
        return RunWithInitRetry(
            () => ExecuteOnce(args, cwd, leanPath, streamOutput, progress, environment, internalErrors),
            (code, output) => ShouldRetryInitFailure(args[0], code, output), Thread.Sleep, beforeRetry);
    }

    static (int Code, string Output, string Stdout, string Stderr) ExecuteOnce(string[] command, string? cwd,
        string? leanPath, bool streamOutput, string? progress, IReadOnlyDictionary<string, string>? environment,
        bool internalErrors)
    {
        var traceStage = progress;
        // Stdout stays the report in tool mode; a redirected stderr names only a stage that outlasts one interval.
        var interactive = IsToolMode && !Console.IsErrorRedirected;
        var announced = interactive && progress is not null;
        if (announced) Console.Error.WriteLine("START " + progress);
        var jobs = IsToolMode && progress is not null ? new JobCount() : null;
        if (IsToolMode)
        {
            progress = null;
            streamOutput = false;
        }
        // Aggregate at the suite boundary; nested build/proof phases feed this summary.
        var summary = streamOutput && progress is not null ? new ProgressSummary(progress) : null;
        streamOutput |= progress is not null;
        var args = PrepareProcessCommand(command, cwd ?? Root);
        var start = new ProcessStartInfo(args[0])
        {
            WorkingDirectory = cwd ?? Root,
            UseShellExecute = false,
            RedirectStandardOutput = true,
            RedirectStandardError = true,
            StandardOutputEncoding = Encoding.UTF8,
            StandardErrorEncoding = Encoding.UTF8,
            CreateNoWindow = true
        };

        foreach (var arg in args.Skip(1))
            start.ArgumentList.Add(arg);

        if (leanPath is not null)
            start.Environment["LEAN_PATH"] = leanPath;
        ConfigureChildEnvironment(start.Environment);
        foreach (var (name, value) in environment ?? new Dictionary<string, string>())
            start.Environment[name] = value;

        using var slot = AcquireCheckSlot();
        if (progress is not null) Console.WriteLine("START " + progress);
        var startedAtUtc = DateTimeOffset.UtcNow;
        var elapsed = Stopwatch.StartNew();
        using var process = new Process { StartInfo = start };
        try
        {
            if (!process.Start())
                throw new InvalidOperationException("Process did not start");
        }
        catch (System.ComponentModel.Win32Exception exception) when (exception.NativeErrorCode is 2 or 3)
        {
            throw new InvalidOperationException("Required command not found: " + args[0], exception);
        }
        var traceDirectory = Environment.GetEnvironmentVariable("LEANCIL_TRACE_DIRECTORY");
        var transcript = $"{Environment.ProcessId}-{Guid.NewGuid():N}.log";
        if (!string.IsNullOrWhiteSpace(traceDirectory)) Directory.CreateDirectory(traceDirectory);
        using var traceWriter = string.IsNullOrWhiteSpace(traceDirectory) ? null :
            TextWriter.Synchronized(new StreamWriter(Path.Combine(traceDirectory, transcript), false, Encoding.UTF8));
        var stdout = CaptureOutput(process.StandardOutput, streamOutput ? Console.Out : TextWriter.Null, summary,
            traceWriter, jobs);
        var stderr = CaptureOutput(process.StandardError, streamOutput ? Console.Error : TextWriter.Null, summary,
            traceWriter, jobs);
        if (summary is null)
        {
            if (IsToolMode && traceStage is not null)
                while (!process.WaitForExit(interactive ? InteractiveProgressInterval : RedirectedProgressInterval))
                {
                    Console.Error.WriteLine($"PROGRESS {traceStage}{jobs} ({elapsed.Elapsed.TotalSeconds:F0}s)");
                    announced = true;
                }
            else
                process.WaitForExit();
        }
        else
            while (!process.WaitForExit(10_000)) summary.Report();

        var output = stdout.GetAwaiter().GetResult();
        var error = stderr.GetAwaiter().GetResult();
        if (progress is not null)
            Console.WriteLine($"END {progress} (exit {process.ExitCode}, {elapsed.Elapsed.TotalSeconds:F1}s)");
        if (announced)
            Console.Error.WriteLine($"END {traceStage} (exit {process.ExitCode}, {elapsed.Elapsed.TotalSeconds:F1}s)");
        Trace(traceStage ?? string.Join(" ", args.Take(2)), startedAtUtc, start.WorkingDirectory, elapsed.Elapsed, process.ExitCode, transcript, args);
        if (internalErrors && LeanOutput.RejectedSuccess(args, process.ExitCode, output + error) is { } rejected)
            throw rejected;
        return (process.ExitCode, output + error, output, error);
    }

    static void Trace(string stage, DateTimeOffset startedAtUtc, string cwd, TimeSpan elapsed, int exitCode, string transcript, string[] command)
    {
        var traceDirectory = Environment.GetEnvironmentVariable("LEANCIL_TRACE_DIRECTORY");
        if (string.IsNullOrWhiteSpace(traceDirectory)) return;
        Directory.CreateDirectory(traceDirectory);
        // Concurrent commands in one process append to the same trace file.
        lock (TraceGate)
            File.AppendAllText(Path.Combine(traceDirectory, TraceFile), JsonSerializer.Serialize(new {
            stage, startedAtUtc, processId = Environment.ProcessId, cwd, durationSeconds = elapsed.TotalSeconds,
            exitCode, transcript, command, suite = Environment.GetEnvironmentVariable("LEANCIL_SUITE")
        }) + "\n");
    }

    static string Run(IEnumerable<string> command, string? cwd = null, string? leanPath = null,
        bool streamOutput = false, string? progress = null, IReadOnlyDictionary<string, string>? environment = null,
        Action? beforeRetry = null)
    {
        var args = command.ToArray();
        var result = Execute(args, cwd, leanPath, streamOutput, progress, environment, beforeRetry: beforeRetry);

        return result.Code == 0 ? result.Output : throw CommandFailure(result.Code, args, result.Output);
    }

    static InvalidOperationException CommandFailure(int code, string[] args, string output) =>
        new($"Command failed ({code}): {string.Join(' ', args)}\n{output}");
}

/// <summary>
/// Recognizes Windows DLL-initialization exits (`0xC0000142`, `STATUS_DLL_INIT_FAILED`), both as a direct child exit
/// code (`-1073741502`) and as Lake's unlocated `error: Lean exited with code 3221225794` line.
/// </summary>
internal static partial class ProcessInitFailures
{
    internal const int StatusDllInitFailed = unchecked((int)0xC0000142);

    [GeneratedRegex(@"\ACommand failed \((?:-1073741502|3221225794|0x[Cc]0000142)\):")]
    private static partial Regex CommandFailedPrefix { get; }

    [GeneratedRegex(@"^error: Lean exited with code (?:3221225794|-1073741502)$")]
    private static partial Regex LakeLeanInitLine { get; }

    [GeneratedRegex(@"^Some required (?:targets|builds) logged failures:")]
    private static partial Regex FailureList { get; }

    internal static bool IsExitCode(int code) => code == StatusDllInitFailed;

    internal static bool IsLakeExecutable(string executable)
    {
        var name = executable[(executable.LastIndexOfAny(['/', '\\']) + 1)..];
        if (name.EndsWith(".exe", StringComparison.OrdinalIgnoreCase)) name = name[..^".exe".Length];
        return name.Equals("lake", StringComparison.OrdinalIgnoreCase);
    }

    /// <summary>
    /// Module names whose failed Lake job ended with `error: Lean exited with code 3221225794` (or `null` outside any
    /// job header). Ignores successful jobs and continuations of located Lean messages so proof-authored multiline
    /// diagnostics cannot forge an init failure.
    /// </summary>
    internal static List<string?> LakeInitModules(string output, IReadOnlyCollection<string>? hidden = null)
    {
        var modules = new List<string?>();
        string? module = null;
        var failedJob = true;
        var inLocatedMessage = false;
        foreach (var line in output.ReplaceLineEndings("\n").Split('\n'))
        {
            if (LeanOutput.Job.Match(line) is { Success: true } job)
            {
                failedJob = line[0] == '\u2716';
                module = job.Groups["module"].Value;
                inLocatedMessage = false;
                continue;
            }
            if (FailureList.IsMatch(line))
            {
                failedJob = false;
                module = null;
                inLocatedMessage = false;
                continue;
            }
            if (LeanOutput.Located.IsMatch(line))
            {
                inLocatedMessage = true;
                continue;
            }
            if (line.StartsWith("trace: .> ", StringComparison.Ordinal))
            {
                inLocatedMessage = false;
                continue;
            }
            if (!failedJob || inLocatedMessage) continue;
            if (module is not null && hidden?.Contains(module) == true) continue;
            if (LakeLeanInitLine.IsMatch(line)) modules.Add(module);
        }
        return modules;
    }

    internal static bool IsLakeLeanInitFailure(string output, IReadOnlyCollection<string>? hidden = null) =>
        LakeInitModules(output, hidden).Count > 0;

    internal static bool IsFailureMessage(string message, IReadOnlyCollection<string>? hidden = null) =>
        CommandFailedPrefix.IsMatch(message) || IsLakeLeanInitFailure(message, hidden);
}
