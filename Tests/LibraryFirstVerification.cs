#!/usr/bin/env dotnet
#:property PublishAot=false
#:include ../scripts/Verification/Verification.cs
#:include ../scripts/Checking/DeepChecks.cs
#:include ../scripts/Checking/FailureReports.cs
#:include ../scripts/Checking/BindingImage.cs
#:include ../scripts/Checking/LeanDiagnostics.cs
#:include ../scripts/Checking/DeepCheckInputs.cs

using System.Text.Json;

// Exercise the real CLI without rebuilding every imported module in a second cache.
var directory = Directory.CreateTempSubdirectory("lc-").FullName;
try
{
    var tool = Path.Combine(directory, "tool");
    CopyTree(Path.GetDirectoryName(ExtractorPath)!, tool);
    var executable = Path.Combine(tool, Path.GetFileName(ExtractorPath));
    var output = Path.Combine(directory, "add");
    var proof = At("Examples/Proofs/Add.lean");
    Run(["dotnet", executable, "extract", At("Examples/Assembly/bin/Examples.dll"),
        "Arithmetic::Add(ulong,ulong)", output]);

    var sources = CommonInputs(libraryOnly: true);
    using var prepared = new Program { importClosureFirst = true };
    var roots = prepared.ClosureRoots(File.ReadAllText(proof), output, null, ExtractionIdentity.Read(output))
        ?? throw new InvalidOperationException("Addition requires the whole framework.");
    var modules = ImportClosure(sources, roots, name => File.ReadAllText(At(name)))
        ?? throw new InvalidOperationException("Addition has no proper framework import closure.");
    prepared.Library(sources);

    // Completion asks Lake for every source. Leave it only the compiled imports and two broken roots.
    var framework = Path.Combine(tool, "verification");
    var retained = modules.Concat(CertifiedLibraryRoots).Select(ModuleSource).ToHashSet(StringComparer.Ordinal);
    foreach (var file in sources.Keys.Where(IsCertifiedLibrarySource).Except(retained).ToArray())
    {
        File.Delete(Path.Combine(framework, file));
        sources.Remove(file);
    }
    const string missing = "UnavailableOutsideClosure";
    foreach (var root in CertifiedLibraryRoots)
    {
        var name = root + ".lean";
        var path = Path.Combine(framework, name);
        File.WriteAllText(path, $"import {root}.{missing}\n");
        sources[name] = Sha(path);
    }
    var (wholeKey, _) = prepared.LibraryIdentity(sources);
    var key = ClosureKey(wholeKey, modules);
    var cache = Path.Combine(directory, "cache");
    var entry = Path.Combine(cache, key);
    var manifest = CopyClosure(prepared.library!, prepared.libraryManifest!, entry, modules);
    if (!ClosureManifest(manifest, sources, modules))
        throw new InvalidOperationException("The selected module files do not cover the proof's imports.");
    prepared.WriteLibraryReceipt(entry, key, manifest);
    File.WriteAllText(ClosureRecord(cache, wholeKey), key);

    var descriptor = Path.Combine(directory, "missing-library.json");
    var certificate = Path.Combine(output, "verified.json");
    CheckCompletion("first");
    CheckCompletion("retry");
    Console.WriteLine($"PASS both commands check {modules.Length} certified imports and try the release once each");

    void CheckCompletion(string name)
    {
        var trace = Path.Combine(directory, name);
        File.Delete(certificate);
        var result = Execute(["dotnet", executable, "verify", output, "--proof", proof],
            environment: new Dictionary<string, string>
            {
                ["CI"] = "false", ["GITHUB_ACTIONS"] = "false", ["LEANCIL_CACHE_DIR"] = cache,
                ["LEANCIL_CERTIFIED_LIBRARY"] = "", ["LEANCIL_CERTIFIED_LIBRARY_SHA256"] = "",
                ["LEANCIL_CERTIFIED_LIBRARY_DESCRIPTOR"] = descriptor,
                ["LEANCIL_TRACE_DIRECTORY"] = trace
            });

        const string completion = "Building the whole certified library for later runs.";
        var completing = result.Stderr.IndexOf(completion, StringComparison.Ordinal);
        var failure = result.Stderr.IndexOf("Stage: Lean library build", StringComparison.Ordinal);
        if (result.Code != 1 || completing < 0 || failure <= completing ||
            !result.Output.Contains(missing, StringComparison.Ordinal) || !File.Exists(certificate))
            throw new InvalidOperationException($"Expected failed completion after {name} proof: " + result.Output);

        var rejection = "Certified library descriptor not found: " + descriptor;
        var attempts = result.Stderr.AsSpan().Count(rejection.AsSpan());
        if (attempts != 1)
            throw new InvalidOperationException(
                $"Expected one descriptor rejection on {name}, got {attempts}: " + result.Stderr);
        if (result.Stderr.IndexOf(rejection, StringComparison.Ordinal) >= completing)
            throw new InvalidOperationException($"Descriptor rejected during completion on {name}: " + result.Stderr);

        var report = JsonSerializer.Deserialize<JsonElement>(File.ReadAllText(certificate));
        if (report.GetProperty("libraryBuild").GetString() != "closure-cache" ||
            report.GetProperty("libraryKey").GetString() != key ||
            !report.GetProperty("libraryModules").EnumerateArray().Select(module => module.GetString())
                .SequenceEqual(modules))
            throw new InvalidOperationException("The certificate does not identify the verified import closure.");
        var requests = Directory.EnumerateFiles(trace, "*.jsonl").SelectMany(File.ReadLines)
            .Select(line => JsonSerializer.Deserialize<JsonElement>(line))
            .Where(row => row.GetProperty("stage").GetString() == "Selecting certified library scope");
        var request = requests.Single().GetProperty("command").EnumerateArray().Select(value => value.GetString());
        if (!request.SequenceEqual(["closure", .. roots]))
            throw new InvalidOperationException("The CLI did not request the imports of the proof and extraction.");
    }
}
finally
{
    DeleteTree(directory);
}

// Only bytes whose hashes the authenticated library supplied may enter the temporary closure.
static SortedDictionary<string, string> CopyClosure(string library, SortedDictionary<string, string> manifest,
    string directory, string[] modules)
{
    var sources = modules.Select(ModuleSource).Concat(LibraryConfiguration).ToHashSet(StringComparer.Ordinal);
    var selected = modules.ToHashSet(StringComparer.Ordinal);
    static string Module(string path, string prefix) => path[prefix.Length..].Split('.')[0].Replace('/', '.');
    bool Include(string file) => sources.Contains(file) ||
        file.StartsWith(".lake/build/bin/leancil-audit", StringComparison.Ordinal) ||
        file.StartsWith(CompiledLibraryPrefix, StringComparison.Ordinal) &&
            selected.Contains(Module(file, CompiledLibraryPrefix)) ||
        file.StartsWith(".lake/build/ir/", StringComparison.Ordinal) &&
            selected.Contains(Module(file, ".lake/build/ir/"));
    var copied = new SortedDictionary<string, string>(StringComparer.Ordinal);
    foreach (var (file, hash) in manifest.Where(pair => Include(pair.Key)))
    {
        var destination = Path.Combine(directory, file);
        Directory.CreateDirectory(Path.GetDirectoryName(destination)!);
        if (!HashAndCopyFile(Path.Combine(library, file), destination, hash))
            throw new InvalidDataException("Certified module changed while copying: " + file);
        copied.Add(file, hash);
    }
    return copied;
}
