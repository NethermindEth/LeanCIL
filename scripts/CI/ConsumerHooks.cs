using System.Diagnostics;
using System.Security.Cryptography;

/// <summary>Run a trusted C# file from the consumer checkout at a workflow boundary.</summary>
internal static class ConsumerHooks
{
    static string Digest(string path)
    {
        using var file = File.OpenRead(path);
        return Convert.ToHexStringLower(SHA256.HashData(file));
    }

    /// <summary>Authenticate the worker's library even if the consumer needs no build.</summary>
    internal static int Build(string root, string script, string library, string expected)
    {
        if (Digest(Path.Combine(library, "cache-manifest.json")) != expected)
            throw new InvalidDataException("Certified library manifest digest mismatch.");
        return script.Length == 0 ? 0 : Run(root, script, "build");
    }

    /// <summary>The consumer may inspect the uploaded results but must leave the local copy intact.</summary>
    internal static int CheckGroup(string root, string script, string results)
    {
        var path = Path.GetFullPath(results);
        var expected = Digest(path);
        int status = Run(root, script, "after-group", path);
        if (Digest(path) != expected) throw new InvalidDataException("after-group changed results.json");
        return status;
    }

    /// <summary>Each hook receives its input name as one argument and runs at the checkout root.</summary>
    internal static int Run(string root, string script, string name, string? results = null)
    {
        var parts = script.Replace('\\', '/').Split('/');
        if (!script.EndsWith(".cs", StringComparison.Ordinal) || script.IndexOfAny([':', '\r', '\n', '\0']) >= 0 ||
            parts.Any(part => part is "" or ".."))
            throw new InvalidDataException($"{name} requires a relative C# file in the consumer checkout.");
        var path = Path.GetFullPath(root);
        foreach (var part in parts)
        {
            path = Path.Combine(path, part);
            if ((File.GetAttributes(path) & FileAttributes.ReparsePoint) != 0)
                throw new InvalidDataException($"Unexpected link in {name} path.");
        }
        if (!File.Exists(path)) throw new InvalidDataException($"{name} must name a file.");
        // Resolve the SDK in the verifier checkout. The consumer may pin an unavailable SDK.
        ProcessStartInfo start = new("dotnet")
        {
            UseShellExecute = false,
            ArgumentList = { "run", "--file", path, "--no-launch-profile",
                "-p:RunWorkingDirectory=" + Path.GetFullPath(root), "--", name }
        };
        start.Environment["LEANCIL_RESULTS"] = results;
        using var process = Process.Start(start) ?? throw new InvalidOperationException("Could not start " + name);
        process.WaitForExit();
        return process.ExitCode;
    }
}
