#!/usr/bin/env dotnet
#:property PublishAot=false
using System.Collections.Concurrent;
using System.Diagnostics;
using System.Runtime.InteropServices;
using System.Security.Cryptography;
using System.Text;
using System.Text.Json;
using System.Text.RegularExpressions;

// dotnet run --file scripts/MeasureWatch.cs -c Release -- <new-output> <cli.dll> <framework-checkout> [adds]
// Run once per CLI with the same checkout, add count and certified library settings. Use short fresh paths.
// timings.jsonl contains run metadata and one row per attempt. cycles.jsonl retains raw reports and stderr.
// The output directory owns the package, traces and isolated cache. Remove it after retaining the evidence.
if (args.Length is < 3 or > 4)
    throw new ArgumentException("Expected fresh output directory, CLI DLL, framework checkout and optional add count.");
var output = Path.GetFullPath(args[0]);
var cli = Path.GetFullPath(args[1]);
var repo = Path.GetFullPath(args[2]);
var adds = args.Length == 4 ? int.Parse(args[3], System.Globalization.CultureInfo.InvariantCulture) : 1;
if (adds < 1 || !File.Exists(cli) || !File.Exists(Path.Combine(repo, "lean-toolchain")) || Path.Exists(output))
    throw new ArgumentException("Use a positive add count, an existing CLI and checkout, and a new output path.");
var clock = Stopwatch.StartNew();
string Make(string name) => Directory.CreateDirectory(Path.Combine(output, name)).FullName;
var package = Make("p");
var source = Make("s");
var temp = Make("t");
var cache = Make("c");
var traces = Make("setup");
var editor = Path.Combine(package, ".lake", "leancil");
var selections = Path.Combine(editor, "selections");
var project = Path.Combine(source, "Example.csproj");
var assembly = Path.Combine(source, "bin", "Example.dll");
var library = Environment.GetEnvironmentVariable("LEANCIL_CERTIFIED_LIBRARY");
var manifest = Environment.GetEnvironmentVariable("LEANCIL_CERTIFIED_LIBRARY_SHA256");
var threads = Environment.GetEnvironmentVariable("LEAN_NUM_THREADS") ?? "4";
var timeout = TimeSpan.FromMinutes(15);
const int sampleMs = 50;
const string first = "First.lean";
const string second = "Second.lean";
var proofs = new Dictionary<string, Proof>();
var retained = new Dictionary<string, Snapshot>();
var messages = new ConcurrentQueue<(long At, string Text)>();
var options = new JsonSerializerOptions { PropertyNamingPolicy = JsonNamingPolicy.CamelCase };
var cliHash = Sha(cli);

static string Hash(byte[] bytes) => Convert.ToHexStringLower(SHA256.HashData(bytes));
static string Sha(string file)
{
    using var stream = File.OpenRead(file);
    return Convert.ToHexStringLower(SHA256.HashData(stream));
}
static JsonElement Read(string file) => JsonSerializer.Deserialize<JsonElement>(File.ReadAllBytes(file));
static string Text(JsonElement item, string name) =>
    item.GetProperty(name).GetString() ?? throw new InvalidDataException("Missing " + name);
static void Require(bool condition, string message)
{
    if (!condition) throw new InvalidDataException(message);
}
void Record(string file, object value)
{
    var line = JsonSerializer.Serialize(value, options);
    File.AppendAllText(Path.Combine(output, file + ".jsonl"), line + "\n");
    if (file == "timings") Console.WriteLine(line);
}
Process Start(string cwd, params string[] command)
{
    var start = new ProcessStartInfo(command[0]) {
        WorkingDirectory = cwd, UseShellExecute = false, RedirectStandardOutput = true,
        RedirectStandardError = true, CreateNoWindow = true
    };
    foreach (var arg in command.Skip(1)) start.ArgumentList.Add(arg);
    foreach (var name in new[] { "TMP", "TEMP", "TMPDIR" }) start.Environment[name] = temp;
    start.Environment["LEAN_NUM_THREADS"] = threads;
    start.Environment["LEANCIL_CACHE_DIR"] = cache;
    start.Environment["LEANCIL_TRACE_DIRECTORY"] = traces;
    start.Environment["LEANCIL_DISABLE_SUCCESS_CACHE"] = "false";
    if (!string.IsNullOrEmpty(library)) start.Environment["LEANCIL_CERTIFIED_LIBRARY"] = Path.GetFullPath(library);
    var watching = command is ["dotnet", _, "watch", ..];
    var child = Process.Start(start)!;
    child.ErrorDataReceived += (_, e) =>
    {
        if (e.Data is not { } text) return;
        if (watching) messages.Enqueue((clock.ElapsedMilliseconds, text));
        Console.Error.WriteLine(text);
    };
    child.BeginErrorReadLine();
    return child;
}
static void Stop(Process child)
{
    if (!child.HasExited) child.Kill(entireProcessTree: true);
    child.WaitForExit();
}
string Run(string cwd, params string[] command)
{
    using var child = Start(cwd, command);
    try
    {
        var text = child.StandardOutput.ReadToEndAsync().WaitAsync(timeout).GetAwaiter().GetResult();
        if (!child.WaitForExit(timeout) || child.ExitCode != 0)
            throw new InvalidOperationException($"Failed {string.Join(' ', command)}\n{text}");
        return text.Trim();
    }
    finally { Stop(child); }
}
var revision = Run(repo, "git", "rev-parse", "HEAD");
var toolchain = Path.Combine(repo, "lean-toolchain");
var pin = File.ReadAllText(toolchain).Trim();
Require(pin == Run(repo, "git", "show", revision + ":lean-toolchain"), "Uncommitted Lean toolchain change.");
File.Copy(toolchain, Path.Combine(package, "lean-toolchain"));
File.WriteAllText(Path.Combine(package, "lakefile.toml"), $"""
    name = "watchbench"
    [[require]]
    name = "leancil"
    git = {JsonSerializer.Serialize(repo.Replace('\\', '/'))}
    rev = "{revision}"
    [[lean_lib]]
    name = "Client"
    """);
Run(package, "lake", "update");
var dependency = Path.Combine(package, ".lake", "packages", "leancil");
Require(Run(dependency, "git", "rev-parse", "HEAD") == revision, "Wrong framework revision.");
File.WriteAllText(project, """
    <Project Sdk="Microsoft.NET.Sdk">
      <PropertyGroup>
        <TargetFramework>net11.0</TargetFramework><Optimize>true</Optimize>
        <OutputPath>bin/</OutputPath><AppendTargetFrameworkToOutputPath>false</AppendTargetFrameworkToOutputPath>
      </PropertyGroup>
    </Project>
    """);
void Method(string name, string body) => File.WriteAllText(Path.Combine(source, name + ".cs"),
    $"namespace Demo; public static class {name} {{ public static ulong Eval(ulong x) => {body}; }}\n");
var body = "x" + string.Concat(Enumerable.Repeat(" + x", adds));
Method("First", body);
Method("Second", "x + x + x");
Method("Other", "x + 7");
Run(source, "dotnet", "build", project, "-c", "Release");
const string shared = "Client/Shared.lean";
Make("p/Client");
var helper = Path.Combine(package, shared);
File.WriteAllText(helper, """
    namespace Client
    theorem one (n : Nat) (h : n = 1) : n = 1 := h
    #print axioms one
    end Client
    """);
foreach (var name in new[] { "First", "Second" })
{
    var file = name + ".lean";
    var path = Path.Combine(package, file);
    var theorem = name + "Proof.valid";
    File.WriteAllText(path, "-- placeholder\n");
    var text = Run(package, "dotnet", cli, "workspace", assembly, $"Demo.{name}::Eval(ulong)",
        "--profile", "scalar", "--proof", path, "--theorem", theorem);
    var key = ExtractedImport.Match(text).Groups[1].Value;
    Require(key.Length > 0, "Missing workspace key: " + text);
    var id = Hash(Encoding.UTF8.GetBytes(file + "\n" + theorem))[..12];
    proofs[file] = new(name, key, theorem, Path.Combine(selections, key, "proofs", id));
    File.WriteAllText(path, $"""
        import Client.Shared
        import Extracted.{key}
        namespace {name}Proof
        theorem valid : Extracted.program.length = 1 := Client.one _ rfl
        #print axioms valid
        end {name}Proof
        """);
}

Record("timings", new
{
    schema = 1, output, cli, cliSha256 = cliHash, repo, revision, toolchain = pin,
    lean = Run(package, "lean", "--version"), dotnet = Run(source, "dotnet", "--version"),
    os = RuntimeInformation.OSDescription, arch = RuntimeInformation.ProcessArchitecture.ToString(),
    cpus = Environment.ProcessorCount, threads, adds, selections = proofs.Count, library, manifest, cache,
    setupMs = clock.ElapsedMilliseconds, assemblySha256 = Sha(assembly), sampleMs,
    rssScope = "One watcher process since launch, excluding children. Sampled peak if OS peak unavailable."
});

traces = Make("traces");
var previous = new Dictionary<string, int>();
JsonElement[] NewStages()
{
    var events = new List<JsonElement>();
    foreach (var file in Directory.EnumerateFiles(traces, "*.jsonl"))
    {
        var lines = File.ReadAllLines(file);
        foreach (var line in lines.Skip(previous.GetValueOrDefault(file)))
            events.Add(JsonSerializer.Deserialize<JsonElement>(line));
        previous[file] = lines.Length;
    }
    return events.ToArray();
}

// In-process preparations and proof identity writes leave separate filesystem events.
var activity = new ConcurrentQueue<(string Kind, string Path)>();
Exception? watcherError = null;
FileSystemWatcher Track(string directory, string pattern, bool nested, string kind)
{
    var watcher = new FileSystemWatcher(directory, pattern) { IncludeSubdirectories = nested };
    watcher.Created += (_, e) => activity.Enqueue((kind, e.FullPath));
    watcher.Renamed += (_, e) => activity.Enqueue((kind, e.FullPath));
    watcher.Error += (_, e) => watcherError = e.GetException();
    watcher.EnableRaisingEvents = true;
    return watcher;
}
using var scratchEvents = Track(temp, "leancil-editor-*", false, "scratch");
using var identityEvents = Track(selections, "identity.json", true, "identity");

void CheckSources(Proof proof, JsonElement state, JsonElement certificate)
{
    var sources = state.GetProperty("Sources");
    var inputs = certificate.GetProperty("inputs");
    foreach (var name in new[] { proof.File, shared, "lakefile.toml", "lake-manifest.json", "lean-toolchain" })
    {
        var path = Path.GetFullPath(name, package);
        var expected = Sha(path);
        Require(Text(sources, name) == expected && Text(inputs, "consumer:" + path) == expected,
            $"Wrong input {name} for {proof.File}.");
    }
    if (sources.TryGetProperty("watch:extractor", out var extractor))
        Require(extractor.GetString() == cliHash, "Wrong watch executable.");
}

Evidence CheckProof(Proof proof, JsonElement row, string assemblyHash, DateTime saved, bool expected)
{
    var rechecked = row.GetProperty("rechecked").GetBoolean();
    var state = Read(proof.State);
    var certificate = Read(proof.Certificate);
    var identity = Read(proof.Identity);
    var snapshot = new Snapshot(Sha(proof.Certificate), Sha(proof.Identity), Sha(proof.State));
    var generated = Path.Combine(proof.Directory, "Extracted.lean");
    var sourceHash = Sha(generated);
    var symbolPath = Path.Combine(editor, "ExtractedSymbols", proof.Key + ".lean");
    var symbols = File.Exists(symbolPath) ? Sha(symbolPath) : null;
    var compiled = Path.Combine(package, ".lake", "leancil-editor", ".lake", "build", "lib", "lean",
        "Extracted", proof.Key + ".olean");
    var assemblyPath = Path.GetFullPath(Text(identity, "assemblyPath"), proof.Directory);
    var comparison = OperatingSystem.IsWindows() ? StringComparison.OrdinalIgnoreCase : StringComparison.Ordinal;

    Require(rechecked == expected && Text(row, "status") == "verified" && Text(state, "Status") == "verified" &&
        Text(certificate, "theorem") == proof.Theorem && Text(identity, "entry") == proof.Entry &&
        !certificate.GetProperty("axioms").EnumerateArray().Any(a => a.GetString() == "sorryAx"),
        $"Unexpected verification for {proof.File}.");
    Require(Text(identity, "extractorSha256") == cliHash && assemblyPath.Equals(assembly, comparison) &&
        Text(identity, "assemblySha256") == Text(certificate, "assemblySha256") &&
        Text(certificate, "identitySha256") == snapshot.Identity &&
        (!state.TryGetProperty("Certificate", out var digest) || digest.GetString() == snapshot.Certificate),
        $"Certificate does not belong to {proof.File}.");
    Require(Text(state, "Extracted") == sourceHash && Text(identity, "generatedSha256") == sourceHash &&
        Sha(Path.Combine(editor, "Extracted", proof.Key + ".lean")) == sourceHash &&
        state.GetProperty("Symbols").GetString() == symbols, $"Mismatched editor modules for {proof.File}.");
    CheckSources(proof, state, certificate);

    var report = row.GetProperty("report");
    double? latency = null;
    if (rechecked)
    {
        Require(Text(identity, "assemblySha256") == assemblyHash && Text(report, "result") == "verified" &&
            Text(report, "theorem") == proof.Theorem && Text(report.GetProperty("method"), "assemblySha256") ==
            assemblyHash, $"Verification reported a stale assembly for {proof.File}.");
        latency = (File.GetLastWriteTimeUtc(proof.Certificate) - saved).TotalMilliseconds;
        Require(latency >= 0, $"Certificate predates the edit for {proof.File}.");
    }
    else
    {
        // An unaffected method may keep an older assembly hash. Its actual evidence must stay byte-identical.
        Require(report.ValueKind == JsonValueKind.Null && retained.TryGetValue(proof.File, out var prior) &&
            prior == snapshot, $"The retained result changed for {proof.File}.");
    }
    retained[proof.File] = snapshot;
    var instructions = identity.GetProperty("methods")[0].GetProperty("instructions").GetArrayLength();
    return new(proof.File, rechecked, snapshot.Certificate, snapshot.Identity, Text(identity, "assemblySha256"),
        sourceHash, instructions, new FileInfo(generated).Length, File.Exists(compiled) ? new FileInfo(compiled).Length
            : null, latency);
}

Evidence[] CheckCycle(JsonElement cycle, string label, string assemblyHash, DateTime saved, string[] expected)
{
    var passed = cycle.GetProperty("passed").GetBoolean();
    var rows = cycle.GetProperty("results").EnumerateArray().ToDictionary(row => Text(row, "proof"));
    Require(rows.Count == proofs.Count && cycle.GetProperty("build").GetArrayLength() == 0 &&
        Sha(cli) == cliHash, "Unexpected watch inputs, proof count or build diagnostics.");
    var evidence = new List<Evidence>();
    foreach (var proof in proofs.Values)
    {
        var row = rows[proof.File];
        Require(Text(row, "module") == "Extracted." + proof.Key && Text(row, "theorem") == proof.Theorem &&
            Text(row, "method") == proof.Method && Text(row, "profile") == "scalar",
            $"Wrong selection for {proof.File}.");
        if (passed) evidence.Add(CheckProof(proof, row, assemblyHash, saved, expected.Contains(proof.File)));
        else
        {
            Require(label == "rapid" && Text(row, "status") == "stale" &&
                row.GetProperty("report").ValueKind == JsonValueKind.Null &&
                !File.Exists(proof.Certificate) && !File.Exists(proof.State),
                $"Superseded work published a result or retained evidence for {proof.File}.");
        }
    }
    return [.. evidence];
}

long watcherPeakRssBytes = 0;
async Task<(JsonElement Cycle, long Published)> ReadCycle(Process process)
{
    var line = process.StandardOutput.ReadLineAsync().WaitAsync(timeout);
    while (!line.IsCompleted)
    {
        try
        {
            process.Refresh();
            var current = process.WorkingSet64;
            var peak = OperatingSystem.IsMacOS() ? current : process.PeakWorkingSet64;
            watcherPeakRssBytes = Math.Max(watcherPeakRssBytes, Math.Max(peak, current));
        }
        catch (InvalidOperationException) when (process.HasExited) { break; }
        await Task.WhenAny(line, Task.Delay(sampleMs));
    }
    var text = await line ?? throw new InvalidOperationException("Watch exited without reporting a cycle.");
    var published = clock.ElapsedMilliseconds;
    return (JsonSerializer.Deserialize<JsonElement>(text), published);
}

static string[] CompiledModules(string directory, JsonElement[] stages)
{
    var transcripts = stages.Where(stage => stage.GetProperty("command").EnumerateArray()
        .Select(arg => arg.GetString()).ToArray() is ["lake", "build", ..]);
    return [.. transcripts.SelectMany(stage => File.ReadLines(Path.Combine(directory, Text(stage, "transcript"))))
        .Select(line => BuiltModule.Match(line)).Where(match => match.Success)
        .Select(match => match.Groups[1].Value)];
}

void ReportAttempt(string label, int attempt, Process process, JsonElement cycle, long started, long saved,
    DateTime savedUtc, long published, string assemblyHash, Evidence[] evidence)
{
    if (watcherError is not null) throw watcherError;
    var cycleNumber = cycle.GetProperty("cycle").GetInt32();
    var passed = cycle.GetProperty("passed").GetBoolean();
    var stages = NewStages();
    var commands = stages.Select(stage => stage.GetProperty("command").EnumerateArray()
        .Select(arg => arg.GetString()!).ToArray()).ToArray();
    var names = stages.Select(stage => Text(stage, "stage")).ToArray();
    var compiled = CompiledModules(traces, stages);
    var completions = evidence.Where(item => item.Rechecked).Select(item => item.CertificateMs).Order().ToArray();
    var work = new HashSet<(string Kind, string Path)>();
    while (activity.TryDequeue(out var item)) work.Add(item);
    var feedback = new List<Feedback>();
    while (messages.TryDequeue(out var message)) feedback.Add(new(message.At - saved, message.Text));
    var progress = feedback.Where(item => item.Text.StartsWith($"Cycle {cycleNumber}: ", StringComparison.Ordinal))
        .Select(item => item.FromLatestSaveMs).ToArray();
    var reuse = feedback.Select(item => WatchPreparation.Match(item.Text))
        .FirstOrDefault(match => match.Success && match.Groups["cycle"].Value == $"{cycleNumber}");
    int? Count(string group) => reuse is not null ? int.Parse(reuse.Groups[group].Value,
        System.Globalization.CultureInfo.InvariantCulture) : null;
    var workers = commands.Where(command => command is ["dotnet", _, "verify", _, ..]).ToArray();
    var separate = workers.Select(command => Path.GetFullPath(command[3])).ToHashSet(
        OperatingSystem.IsWindows() ? StringComparer.OrdinalIgnoreCase : StringComparer.Ordinal);
    var inProcess = evidence.Count(item => item.Rechecked && !separate.Contains(proofs[item.Proof].Directory));
    var replays = names.Count(name => name.Contains("kernel replay of consumer", StringComparison.OrdinalIgnoreCase));

    Record("cycles", new { label, attempt, started, saved, savedUtc, published, cycle, feedback });
    Record("timings", new
    {
        label, attempt, passed, current = passed, cycle = cycleNumber, seconds = cycle.GetProperty("seconds"),
        fromStartMs = published - started, fromLatestSaveMs = published - saved, assemblyHash, evidence,
        firstCertificateMs = completions.FirstOrDefault(), lastCertificateMs = completions.LastOrDefault(),
        watcherProcessId = process.Id, watcherPeakRssBytes,
        firstProofFeedbackMs = progress.FirstOrDefault(), lastProofFeedbackMs = progress.LastOrDefault(),
        prepared = Count("prepared"), reused = Count("reused"),
        scratchExtractions = work.Count(item => item.Kind == "scratch"),
        proofIdentities = work.Count(item => item.Kind == "identity"),
        proofs = names.Count(name => name == "Building fresh consumer proof and dependencies"),
        certificates = names.Count(name => name == "Checking consumer extraction certificate"),
        replays, verifies = workers.Length, inProcessVerified = passed ? inProcess : (int?)null,
        proofModulesBuilt = compiled.Count(name => name.StartsWith("LeanCILProof", StringComparison.Ordinal)),
        audits = commands.Count(c => c.Length > 0 && Path.GetFileNameWithoutExtension(c[0]) == "leancil-audit"),
        imports = commands.Count(c => c.Contains("--imports")), compiled,
        projectBuilds = commands.Count(c => c is ["dotnet", "build", ..]),
        builds = commands.Count(c => c.Length > 1 && c[1] == "build"),
        traceTranscripts = stages.Select(stage => stage.GetProperty("transcript").GetString())
    });
    Console.Error.WriteLine($"{label} #{attempt}: {(passed ? "current" : "superseded")} in {published - saved} ms, " +
        $"{completions.Length} new certificates, {replays} proof replays, watcher peak {watcherPeakRssBytes} bytes.");
}

string[] watch = ["dotnet", cli, "watch", package, "--project", project, "--format", "json"];
Process? live = null;
async Task Measure(string label, string[] expected, Action? edit = null)
{
    const int rapidSaves = 3;
    const int intervalMs = 80;
    activity.Clear();
    messages.Clear();
    Console.Error.WriteLine($"Starting {label}.");
    var started = clock.ElapsedMilliseconds;
    var saves = new List<(long At, DateTime Utc)> { (started, DateTime.UtcNow) };
    var process = live ??= Start(package, label == "first" ? [.. watch, "--once"] : watch);
    edit?.Invoke();
    var pending = ReadCycle(process);
    if (label == "rapid")
    {
        // Wait for an invalidated certificate so the saves overlap real work instead of one debounce interval.
        while (proofs.Values.All(proof => File.Exists(proof.Certificate)))
        {
            if (pending.IsCompleted) throw new InvalidOperationException("No verification to supersede.");
            await Task.Delay(20);
        }
        for (var index = 0; index < rapidSaves; index++)
        {
            if (index != 0) await Task.Delay(intervalMs);
            saves.Add((clock.ElapsedMilliseconds, DateTime.UtcNow));
            File.AppendAllText(helper, $"\n-- rapid save {index}\n");
        }
    }
    for (var attempt = 1; ; attempt++)
    {
        var (cycle, published) = await pending;
        var (saved, savedUtc) = saves.Last(save => save.At <= published);
        var assemblyHash = Sha(assembly);
        var evidence = CheckCycle(cycle, label, assemblyHash, savedUtc, expected);
        await Task.Delay(sampleMs);
        ReportAttempt(label, attempt, process, cycle, started, saved, savedUtc, published, assemblyHash, evidence);
        if (!cycle.GetProperty("passed").GetBoolean())
        {
            Require(attempt <= rapidSaves, "No current result after rapid saves.");
            pending = ReadCycle(process);
            continue;
        }
        Require(label != "rapid" || attempt > 1, "Rapid saves did not supersede a cycle.");
        if (label == "first")
        {
            await process.WaitForExitAsync().WaitAsync(timeout);
            Require(process.ExitCode == 0, "Initial watch failed.");
            process.Dispose();
            live = null;
            watcherPeakRssBytes = 0;
        }
        return;
    }
}

try
{
    await Measure("first", [first, second]);
    await Measure("unchanged", []);
    await Measure("proof", [first], () => File.AppendAllText(Path.Combine(package, first), "\n-- proof edit\n"));
    await Measure("shared", [first, second], () => File.AppendAllText(helper, "\n-- shared edit\n"));
    await Measure("selected", [first], () => Method("First", body + " + 1"));
    await Measure("unrelated", [], () => Method("Other", "x + 8"));
    await Measure("rapid", [first, second], () => File.AppendAllText(helper, "\n-- start overlap\n"));
}
finally
{
    if (live is not null) { Stop(live); live.Dispose(); }
}

sealed record Proof(string Name, string Key, string Theorem, string Directory)
{
    public string File => Name + ".lean";
    public string Method => $"Demo.{Name}::Eval(ulong)";
    public string Entry => $"System.UInt64 Demo.{Name}::Eval(System.UInt64)";
    public string State => Path.Combine(Directory, "watch.json");
    public string Identity => Path.Combine(Directory, "identity.json");
    public string Certificate => Path.Combine(Directory, "verified.json");
}

sealed record Snapshot(string Certificate, string Identity, string State);
sealed record Feedback(long? FromLatestSaveMs, string Text);
sealed record Evidence(string Proof, bool Rechecked, string Certificate, string Identity, string Assembly,
    string GeneratedSha256, int Instructions, long GeneratedBytes, long? EditorOleanBytes, double? CertificateMs);

partial class Program
{
    [GeneratedRegex(@"import Extracted\.([A-Za-z0-9_]+)")]
    private static partial Regex ExtractedImport { get; }

    [GeneratedRegex(@"\bBuilt (\S+)")]
    private static partial Regex BuiltModule { get; }

    [GeneratedRegex(@"^Watch cycle (?<cycle>\d+): prepared (?<prepared>\d+), reused (?<reused>\d+)")]
    private static partial Regex WatchPreparation { get; }
}
