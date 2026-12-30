using System.Diagnostics;
using System.Text.RegularExpressions;

/// <summary>Admit optional inputs from a trusted worker without relying on its checkout paths.</summary>
internal static partial class ConsumerReuse
{
    [GeneratedRegex(@"\A[0-9a-f]{64}\z")]
    private static partial Regex DigestPattern { get; }

    static int Dotnet(string[] arguments)
    {
        ProcessStartInfo start = new("dotnet") { UseShellExecute = false };
        foreach (var argument in arguments) start.ArgumentList.Add(argument);
        using var process = Process.Start(start) ?? throw new InvalidOperationException("Could not start dotnet.");
        process.WaitForExit();
        return process.ExitCode;
    }

    /// <summary>Only an authenticated archive that passes its own kernel replay can replace a fresh build.</summary>
    internal static int Prepare(string temp, string output, string manifest, string archive,
        Func<string[], int>? run = null)
    {
        run ??= Dotnet;
        var candidate = Path.Combine(temp, "candidate");
        var restored = DigestPattern.IsMatch(manifest) && DigestPattern.IsMatch(archive) &&
            run(["run", "--file", "scripts/LibraryArchive.cs", "-c", "Release", "--", "restore",
                Path.Combine(temp, "cached-library"), candidate, manifest, archive]) == 0 &&
            run(["run", "--file", "scripts/PrepareLibrary.cs", "--", candidate, "--reuse", manifest]) == 0;
        if (!restored)
        {
            int status = run(["run", "--file", "scripts/PrepareLibrary.cs", "--", Path.Combine(temp, "library")]);
            if (status != 0) return status;
        }
        File.AppendAllText(output, restored ? "directory=candidate\n" : "directory=library\n");
        return 0;
    }

    /// <summary>Pair each local support manifest with its own producer digest, in the same order.</summary>
    internal static void Support(bool fresh, string group, string directory, string digests,
        Action<string, string?> set)
    {
        const string files = "LEANCIL_CONSUMER_SUPPORT";
        const string expected = "LEANCIL_CONSUMER_SUPPORT_SHA256";
        const string enabled = "LEANCIL_RESTORE_CONSUMER_SUPPORT";
        set(files, null);
        set(expected, null);
        set(enabled, null);
        if (fresh || group == "audit" || digests.Length == 0) return;
        var keys = digests.Split(',');
        if (directory.Length == 0 || directory.Contains(Path.PathSeparator) || !keys.All(DigestPattern.IsMatch))
            throw new InvalidDataException("Expected a support directory and comma-separated SHA256 digests.");
        string Manifest(string digest) => Path.Combine(directory, digest + ".json");
        var present = keys.Where(key => File.Exists(Manifest(key))).ToArray();
        if (present.Length == 0) return;
        set(files, string.Join(Path.PathSeparator, present.Select(Manifest)));
        set(expected, string.Join(',', present));
        set(enabled, "true");
    }
}
