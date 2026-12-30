using System.Diagnostics;
using System.Security.Cryptography;
using System.Text.Json;
using System.Text.RegularExpressions;

/// <summary>Prepare a pinned consumer package and run optional C# hooks from the caller checkout.</summary>
internal static partial class ConsumerHooks
{
    [GeneratedRegex(@"\A[A-Za-z_][A-Za-z0-9_-]*\z")]
    private static partial Regex PackageName { get; }

    internal sealed record Package(string RelativePath, string Verifier, string Revision);
    sealed record Dependency(string name, string type, string rev, string url);
    sealed record Manifest(string lakeDir, string packagesDir, Dependency[] packages);
    static readonly JsonSerializerOptions LockFile = new() { AllowDuplicateProperties = false };

    static string Digest(string path)
    {
        using var file = File.OpenRead(path);
        return Convert.ToHexStringLower(SHA256.HashData(file));
    }

    /// <summary>Authenticate the worker's library before executing a Lake configuration or a build hook.</summary>
    internal static int Build(string root, string script, string library, string expected,
        Package? package = null, Func<ProcessStartInfo, int>? resolve = null)
    {
        void RequireLibrary()
        {
            if (Digest(Path.Combine(library, "cache-manifest.json")) != expected)
                throw new InvalidDataException("Certified library manifest digest mismatch.");
        }
        RequireLibrary();
        if (package is not null)
        {
            var status = ResolvePackage(root, package, resolve ?? Execute);
            if (status != 0) return status;
            RequireLibrary();
        }
        return script.Length == 0 ? 0 : Run(root, script, "build");
    }

    static void CheckManifest(string path, string revision)
    {
        Manifest? manifest;
        try { manifest = JsonSerializer.Deserialize<Manifest>(File.ReadAllText(path), LockFile); }
        catch (JsonException error) { throw new InvalidDataException("Invalid lake-manifest.json.", error); }
        if (manifest is not { lakeDir: ".lake", packagesDir: ".lake/packages", packages: not null })
            throw new InvalidDataException("Expected .lake and .lake/packages in lake-manifest.json.");
        Dictionary<string, string> pins = new(StringComparer.Ordinal);
        foreach (var dependency in manifest.packages)
        {
            if (dependency is not { type: "git", name: not null, rev: { Length: 40 } } ||
                string.IsNullOrWhiteSpace(dependency.url) ||
                !PackageName.IsMatch(dependency.name) ||
                !dependency.rev.All(char.IsAsciiHexDigit) || !pins.TryAdd(dependency.name, dependency.rev))
                throw new InvalidDataException("Expected distinct Git dependencies pinned to full revisions.");
        }
        if (pins.GetValueOrDefault("leancil") != revision)
            throw new InvalidDataException("Pin leancil in lake-manifest.json to the workflow revision " + revision);
    }

    static int ResolvePackage(string root, Package package, Func<ProcessStartInfo, int> resolve)
    {
        var relative = package.RelativePath.TrimEnd('/', '\\');
        var directory = CheckoutPath(root, relative, "proof-root");
        string Input(string file)
        {
            var path = CheckoutPath(directory, file, "proof-root");
            return File.Exists(path) ? path : throw new InvalidDataException("Expected a file: " + path);
        }
        string? Config(string file) => File.Exists(Path.Combine(directory, file)) ? Digest(Input(file)) : null;
        (string, string, string?, string?) Pins() =>
            (Digest(Input("lake-manifest.json")), Digest(Input("lean-toolchain")),
                Config("lakefile.toml"), Config("lakefile.lean"));
        // Lake must use this package's configuration and leave the checked-in pins intact.
        var expected = File.ReadAllText(Path.Combine(package.Verifier, "lean-toolchain")).Trim();
        if (expected.Length == 0 || File.ReadAllText(Input("lean-toolchain")).Trim() != expected)
            throw new InvalidDataException("Consumer and verifier Lean toolchains differ.");
        CheckManifest(Input("lake-manifest.json"), package.Revision);
        var pins = Pins();
        if (pins is (_, _, null, null))
            throw new InvalidDataException("proof-root must contain lakefile.toml or lakefile.lean.");
        ProcessStartInfo start = new("lake")
        {
            UseShellExecute = false, WorkingDirectory = directory,
            ArgumentList = { "env", "lean", "--version" }
        };
        start.Environment["ELAN_TOOLCHAIN"] = expected;
        int status = resolve(start);
        if (status != 0) return status;
        if (CheckoutPath(root, relative, "proof-root") != directory || pins != Pins())
            throw new InvalidDataException("Resolving dependencies changed the consumer package configuration.");
        return 0;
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

    static string CheckoutPath(string root, string relative, string name)
    {
        var parts = relative.Replace('\\', '/').Split('/');
        if (relative.IndexOfAny([':', '\r', '\n', '\0']) >= 0 || parts.Any(part => part is "" or ".."))
            throw new InvalidDataException($"{name} requires a relative path in the consumer checkout.");
        var path = Path.GetFullPath(root);
        foreach (var part in parts)
        {
            if (part == ".") continue;
            path = Path.Combine(path, part);
            if (!Path.Exists(path)) throw new InvalidDataException($"Missing {name} input: {relative}");
            if ((File.GetAttributes(path) & FileAttributes.ReparsePoint) != 0)
                throw new InvalidDataException($"Unexpected link in {name} path.");
        }
        return path;
    }

    /// <summary>Each hook receives its input name as one argument and runs at the checkout root.</summary>
    internal static int Run(string root, string script, string name, string? results = null)
    {
        if (!script.EndsWith(".cs", StringComparison.Ordinal))
            throw new InvalidDataException($"{name} requires a relative C# file in the consumer checkout.");
        var path = CheckoutPath(root, script, name);
        if (!File.Exists(path)) throw new InvalidDataException($"{name} must name a file.");
        // Resolve the SDK in the verifier checkout. The consumer may pin an unavailable SDK.
        ProcessStartInfo start = new("dotnet")
        {
            UseShellExecute = false,
            ArgumentList = { "run", "--file", path, "--no-launch-profile",
                "-p:RunWorkingDirectory=" + Path.GetFullPath(root), "--", name }
        };
        start.Environment["LEANCIL_RESULTS"] = results;
        return Execute(start);
    }

    static int Execute(ProcessStartInfo start)
    {
        using var process = Process.Start(start) ??
            throw new InvalidOperationException("Could not start " + start.FileName);
        process.WaitForExit();
        return process.ExitCode;
    }
}
