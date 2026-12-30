#!/usr/bin/env dotnet
#:property PublishAot=false
#:include ../scripts/Verification/Verification.cs
#:include ../scripts/Checking/DeepChecks.cs
#:include ../scripts/Checking/FailureReports.cs
#:include ../scripts/Checking/LeanDiagnostics.cs
#:include ../scripts/Checking/BindingImage.cs
#:include ../scripts/Checking/DeepCheckInputs.cs
#:include ../scripts/CI/VerificationTimings.cs

using System.Runtime.InteropServices;
using System.Text.Json;

var directory = At("artifacts/PreparedFixtures-" + Guid.NewGuid().ToString("N"));
var sourceDirectory = Path.Combine(directory, "sources");
Directory.CreateDirectory(sourceDirectory);
var source = Path.Combine(sourceDirectory, "Example.cs");
var include = Path.Combine(sourceDirectory, "Included.cs");
File.WriteAllText(source, "#!/usr/bin/env dotnet\n#:property PublishAot=false\n \t#:include Included.cs\n" +
    "Console.WriteLine(Example.Message + string.Join(\",\", args));\n");
File.WriteAllText(include, "static class Example { public const string Message = \"prepared:\"; }\n");
File.WriteAllText(Path.Combine(directory, ".editorconfig"), "# fixture analyzer configuration\n");
var output = Path.Combine(directory, "bin");
Run(["dotnet", "build", source, "-c", "Release", "--output", output,
    "-p:EnforceCodeStyleInBuild=true", "-p:GenerateDocumentationFile=true"]);
var relative = Path.GetRelativePath(Root, source).Replace('\\', '/');
var files = HashFiles(Directory.EnumerateFiles(output, "*", SearchOption.AllDirectories)
    .Select(path => (Path.GetRelativePath(directory, path).Replace('\\', '/'), path)));
var record = new PreparedFixture("bin/Example.dll", FixtureInputs(relative)!, files);
var prepared = new PreparedFixtures(Run(["dotnet", "--version"]).Trim(), RuntimeInformation.RuntimeIdentifier,
    new() { [relative] = record });
var manifest = Path.Combine(directory, "manifest.json");
var savedPath = Environment.GetEnvironmentVariable(FixtureManifestEnvironment);
var savedDigest = Environment.GetEnvironmentVariable(FixtureDigestEnvironment);
var savedRoot = Environment.GetEnvironmentVariable("LEANCIL_FIXTURE_ROOT");
void Set(PreparedFixtures value)
{
    File.WriteAllText(manifest, JsonSerializer.Serialize(value));
    Environment.SetEnvironmentVariable(FixtureManifestEnvironment, manifest);
    Environment.SetEnvironmentVariable(FixtureDigestEnvironment, Sha(manifest));
}
void Rejected(Action action)
{
    try { action(); }
    catch (InvalidOperationException) { return; }
    throw new Exception("Changed prepared fixture was accepted");
}

void CheckFixtureTimings()
{
    var trace = Path.Combine(directory, "trace");
    var saved = Environment.GetEnvironmentVariable("LEANCIL_TRACE_DIRECTORY");
    try
    {
        var inline = Path.Combine(directory, "inline-trace");
        Environment.SetEnvironmentVariable("LEANCIL_TRACE_DIRECTORY", inline);
        RegisterInlineFixture(relative);
        var direct = FixtureCommand(relative, ["inline"], prepared: false);
        if (Run(direct).Trim() != "prepared:inline" || Run(direct).Trim() != "prepared:inline" ||
            VerificationTimings.Fixtures(VerificationTimings.Collect(inline)) is not
                [{ Decision: "shared", BuildSeconds: null }])
            throw new Exception("An inline shared fixture must retain arguments and record just one decision");

        Environment.SetEnvironmentVariable("LEANCIL_TRACE_DIRECTORY", trace);
        var local = Path.Combine(sourceDirectory, "Local.cs");
        File.Copy(source, local);
        var fallback = Path.GetRelativePath(Root, local).Replace('\\', '/');
        RunFixturesConcurrently([(relative, "Shared"), (fallback, "Local"),
            (relative, "Shared again"), (fallback, "Local again")]);
        if (PreparedFixtureCommand(relative, []) is null || PreparedFixtureCommand(fallback, []) is not null)
            throw new Exception("Execution changed the fixture selection");
        var entryPath = Path.Combine(sourceDirectory, "Entry.cs");
        File.Copy(source, entryPath);
        var entry = Path.GetRelativePath(Root, entryPath).Replace('\\', '/');
        RegisterInlineFixture(entry);
        var command = FixtureCommand(entry, ["one"], prepared: false);
        if (!ReusePreparedFixture(command, Root).SequenceEqual(command) ||
            !ReusePreparedFixture(command, Root).SequenceEqual(command))
            throw new Exception("An inline entry changed the source fallback command");
        File.AppendAllText(manifest, " ");
        Rejected(() => SelectFixture(relative, []));
        var decisions = VerificationTimings.Fixtures(VerificationTimings.Collect(trace));
        if (decisions is not [{ Decision: "shared", BuildSeconds: null }, { Decision: "source", BuildSeconds: > 0 },
                { Decision: "inline", BuildSeconds: null }, { Decision: "failed", BuildSeconds: null }] ||
            decisions[0].Script != relative || decisions[1].Script != fallback ||
            decisions[2].Script != entry || decisions[0].LookupSeconds <= 0)
            throw new Exception("Repeated probes or failed authentication changed the recorded build decisions");
        Console.WriteLine("PASS one preparation per script, separate source build timing and failed authentication");
    }
    finally
    {
        Environment.SetEnvironmentVariable("LEANCIL_TRACE_DIRECTORY", saved);
        Set(prepared);
    }
}

try
{
    Set(prepared);
    CheckFixtureTimings();
    var command = PreparedFixtureCommand(relative, ["one", "two"])!;
    if (Run(command).Trim() != "prepared:one,two" ||
        Run(["dotnet", "run", "--file", source, "--", "nested"]).Trim() != "prepared:nested")
        throw new Exception("Prepared fixture arguments changed");
    var corpus = Path.Combine(directory, "isolated");
    Directory.CreateDirectory(Path.Combine(corpus, "scripts"));
    var probeScripts = File.ReadLines(At("Tests/PreparedFixtures.cs"))
        .Where(line => line.StartsWith("#:include ../scripts/", StringComparison.Ordinal))
        .Select(line => line["#:include ../".Length..]).ToArray();
    // An included script may include further sources by paths relative to its own folder.
    var copiedSources = new HashSet<string>(StringComparer.Ordinal);
    var pendingSources = new Queue<string>(probeScripts);
    while (pendingSources.TryDequeue(out var script))
    {
        var relativeSource = Path.GetRelativePath(Root, Path.GetFullPath(At(script)));
        if (!copiedSources.Add(relativeSource)) continue;
        var copy = Path.Combine(corpus, relativeSource);
        Directory.CreateDirectory(Path.GetDirectoryName(copy)!);
        File.Copy(At(relativeSource), copy);
        foreach (var included in File.ReadLines(At(relativeSource))
            .Where(line => line.StartsWith("#:include ", StringComparison.Ordinal))
            .Select(line => line["#:include ".Length..].Trim()))
            pendingSources.Enqueue(Path.Combine(Path.GetDirectoryName(relativeSource) ?? "", included));
    }
    var probe = Path.Combine(corpus, "Probe.cs");
    File.WriteAllText(probe, "#!/usr/bin/env dotnet\n#:property PublishAot=false\n" +
        string.Join("\n", probeScripts.Select(script => "#:include " + script)) +
        "\nConsole.WriteLine(Root);\n");
    Environment.SetEnvironmentVariable("LEANCIL_FIXTURE_ROOT", Root);
    var probeOutput = Path.Combine(directory, "probe-bin");
    Run(["dotnet", "build", probe, "-c", "Release", "--output", probeOutput,
        "-p:EnforceCodeStyleInBuild=true", "-p:GenerateDocumentationFile=true"]);
    if (Run(["dotnet", Path.Combine(probeOutput, "Probe.dll")]).Trim() != Root)
        throw new Exception("Relocated prepared fixture lost the checkout root");
    var isolated = Run(["dotnet", "run", "--file", probe, "-c", "Release",
        "-p:EnforceCodeStyleInBuild=true", "-p:GenerateDocumentationFile=true"]);
    if (!isolated.TrimEnd().EndsWith(Path.GetFullPath(corpus), StringComparison.Ordinal))
        throw new Exception("Source-built child inherited the prepared fixture's checkout root: " + isolated);
    File.WriteAllText(include, "using System.Net.Http.Headers;\n" + File.ReadAllText(include));
    if (PreparedFixtureCommand(relative, []) is not null) throw new Exception("Changed include reused output");
    var unusedImport = Execute(["dotnet", "run", "--file", source, "--", "unused-import"]);
    if (unusedImport.Code == 0 || !unusedImport.Output.Contains("error IDE0005", StringComparison.Ordinal))
        throw new Exception("Source-built fixture accepted an unused import: " + unusedImport.Output);
    File.WriteAllText(include, "static class Example { public const string Message = \"prepared:\"; }\n");
    foreach (var name in new[] { "Directory.Build.props", "Directory.Build.targets", "Directory.Packages.props",
                 "Directory.Packages.targets", ".editorconfig", "NuGet.Config", "global.json",
                 "Directory.Build.Props", "Nuget.Config" })
    {
        var configuration = Path.Combine(directory, name);
        var original = File.Exists(configuration) ? File.ReadAllText(configuration) : null;
        File.WriteAllText(configuration, "changed build configuration");
        if (PreparedFixtureCommand(relative, []) is not null)
            throw new Exception("New nested configuration reused output: " + name);
        if (original is null) File.Delete(configuration);
        else File.WriteAllText(configuration, original);
    }
    var originalSource = File.ReadAllText(source);
    var projectSource = originalSource.Replace("#:property PublishAot=false\n",
        "#:property PublishAot=false\n#:project Missing.csproj\n", StringComparison.Ordinal);
    File.WriteAllText(source, projectSource);
    if (FixtureInputs(relative) is not null || PreparedFixtureCommand(relative, []) is not null)
        throw new Exception("Project-reference fixture reused an incomplete source closure");
    File.WriteAllText(source, originalSource);
    File.AppendAllText(include, "\n#:project Missing.csproj\n");
    if (FixtureInputs(relative) is not null)
        throw new Exception("Included project reference was omitted from the source closure");
    File.WriteAllText(include, "static class Example { public const string Message = \"prepared:\"; }\n");
    Set(prepared with { Sdk = "incompatible" });
    if (PreparedFixtureCommand(relative, []) is not null) throw new Exception("Changed SDK reused output");
    Set(prepared with { Runtime = "incompatible" });
    if (PreparedFixtureCommand(relative, []) is not null) throw new Exception("Changed RID reused output");
    Set(prepared);
    File.AppendAllText(manifest, " ");
    Rejected(() => PreparedFixtureCommand(relative, []));
    Set(prepared);
    var unexpected = Path.Combine(output, "unexpected.dll");
    File.WriteAllText(unexpected, "extra");
    Rejected(() => PreparedFixtureCommand(relative, []));
    File.Delete(unexpected);
    File.AppendAllText(Path.Combine(output, "Example.dll"), "changed");
    Rejected(() => PreparedFixtureCommand(relative, []));
    Console.WriteLine("PASS prepared fixture execution, includes, SDK/RID binding, manifest and output tampering");
}
finally
{
    Environment.SetEnvironmentVariable(FixtureManifestEnvironment, savedPath);
    Environment.SetEnvironmentVariable(FixtureDigestEnvironment, savedDigest);
    Environment.SetEnvironmentVariable("LEANCIL_FIXTURE_ROOT", savedRoot);
}
