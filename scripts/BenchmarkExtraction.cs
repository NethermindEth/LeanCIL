#!/usr/bin/env dotnet
#:property PublishAot=false
#:property ConcurrentGarbageCollection=false

using System.Diagnostics;
using System.Globalization;
using System.Reflection;
using System.Runtime.CompilerServices;
using System.Security.Cryptography;
using System.Text;
using System.Text.Json;

const string usage = "Usage: dotnet run --file scripts/BenchmarkExtraction.cs -- [--cli <Nethermind.LeanCIL.dll>]... " +
    "[--assembly <assembly.dll>] [--every <1-1000>] [--repetitions <1-20>]";
const string child = "--child";
const int coldProcesses = 10;

var root = Path.GetDirectoryName(Path.GetDirectoryName(Source()))!;
var artifacts = Path.Combine(root, "artifacts", "ExtractionBenchmark");
var outputs = Path.Combine(artifacts, "output");
var selected = Path.Combine(artifacts, "requests.json");
if (args is [child, "select", var listing, var source, var interval])
{
    Select(listing, source, int.Parse(interval, CultureInfo.InvariantCulture));
    return;
}
if (args is [child, var measured, var extractor, var requestFile])
{
    Measure(measured, extractor, requestFile);
    return;
}

List<string> builds = [];
var assembly = Path.Combine(root, "Examples", "Assembly", "bin", "Examples.dll");
var every = 4;
var repetitions = 3;
for (var index = 0; index < args.Length; index++)
{
    var option = args[index];
    if (option is "--help" or "-h")
    {
        Console.WriteLine(usage);
        return;
    }
    var value = ++index < args.Length ? args[index] : "";
    var valid = option switch
    {
        "--cli" or "--assembly" => File.Exists(value),
        "--every" => Count(value, 1000, out every),
        "--repetitions" => Count(value, 20, out repetitions),
        _ => false
    };
    if (!valid)
    {
        Console.Error.WriteLine(usage);
        Environment.ExitCode = 1;
        return;
    }
    if (option == "--cli") builds.Add(Path.GetFullPath(value));
    if (option == "--assembly") assembly = Path.GetFullPath(value);
}
if (builds.Count == 0) builds.Add(Path.Combine(root, "Extractor", "bin", "Nethermind.LeanCIL.dll"));

Directory.CreateDirectory(artifacts);
RunChild("select", builds[0], assembly, every.ToString(CultureInfo.InvariantCulture));
var requests = ReadRequests(selected);
var coldRequests = Enumerable.Range(0, Math.Min(coldProcesses, requests.Length))
    .Select(index => requests[index * requests.Length / Math.Min(coldProcesses, requests.Length)]).ToArray();
List<string> results = ["build,workload,iteration,methods,cpu_ms,allocated_mib,gen2,output_sha256"];
var digests = new Dictionary<int, string>();
var different = false;
for (var iteration = 1; iteration <= repetitions; iteration++)
{
    var order = Enumerable.Range(0, builds.Count);
    foreach (var build in iteration % 2 == 1 ? order : order.Reverse())
    {
        Report(build, iteration, "cold", [.. coldRequests.Select(request => new[] { request })]);
        Report(build, iteration, "separate", [requests]);
        Report(build, iteration, "batch", [requests]);
    }
}
File.WriteAllLines(Path.Combine(artifacts, "results.csv"), results);
if (different) throw new InvalidOperationException("The same methods gave different files; compare output_sha256.");

// Runs one process per request list. Files a build failed to write must be absent from its digest.
void Report(int build, int iteration, string workload, Request[][] lists)
{
    if (Directory.Exists(outputs)) Directory.Delete(outputs, recursive: true);
    var total = new Cost(0, 0, 0);
    foreach (var list in lists)
    {
        var path = Path.Combine(artifacts, workload + ".json");
        File.WriteAllText(path, JsonSerializer.Serialize(list, JsonSerializerOptions.Web));
        var cost = JsonSerializer.Deserialize<Cost>(RunChild(workload, builds[build], path))!;
        total = new(total.CpuMs + cost.CpuMs, total.Allocated + cost.Allocated, total.Gen2 + cost.Gen2);
    }
    var methods = lists.Sum(list => list.Length);
    var digest = OutputDigest();
    if (digests.TryGetValue(methods, out var expected)) different |= digest != expected;
    else digests.Add(methods, digest);
    var allocated = total.Allocated / (double)(1 << 20);
    results.Add(FormattableString.Invariant(
        $"{build + 1},{workload},{iteration},{methods},{total.CpuMs:F0},{allocated:F1},{total.Gen2},{digest}"));
    Console.WriteLine(FormattableString.Invariant(
        $"build {build + 1} {workload,-8} iteration {iteration}: {methods} methods, {total.CpuMs,6:F0} ms CPU, ") +
        FormattableString.Invariant($"{allocated,8:F1} MiB, {total.Gen2,3} gen2, output {digest[..12]}"));
}

string OutputDigest()
{
    using var digest = IncrementalHash.CreateHash(HashAlgorithmName.SHA256);
    foreach (var path in Directory.GetFiles(outputs, "*", SearchOption.AllDirectories).Order(StringComparer.Ordinal))
    {
        var text = File.ReadAllText(path);
        // A manifest names the build that wrote it, the one value that two builds never share.
        if (Path.GetFileName(path) == "identity.json")
        {
            var manifest = JsonSerializer.Deserialize<JsonElement>(text);
            text = text.Replace(manifest.GetProperty("extractorSha256").GetString()!, "", StringComparison.Ordinal);
        }
        digest.AppendData(Encoding.UTF8.GetBytes(Path.GetRelativePath(outputs, path).Replace('\\', '/') + "\0"));
        digest.AppendData(Encoding.UTF8.GetBytes(text + "\0"));
    }
    return Convert.ToHexStringLower(digest.GetHashAndReset());
}

string RunChild(params string[] arguments)
{
    var start = new ProcessStartInfo("dotnet") { UseShellExecute = false, RedirectStandardOutput = true };
    foreach (var argument in (string[])[Assembly.GetExecutingAssembly().Location, child, .. arguments])
        start.ArgumentList.Add(argument);
    using var process = Process.Start(start) ?? throw new InvalidOperationException("Could not start dotnet.");
    var output = process.StandardOutput.ReadToEnd();
    process.WaitForExit();
    return process.ExitCode == 0 ? output
        : throw new InvalidOperationException($"Measurement failed: {string.Join(' ', arguments)}");
}

// Takes one in every so many methods, then keeps those the build accepts, since a batch stops at a rejection.
void Select(string build, string input, int step)
{
    var cli = Load(build);
    using var signatures = new StringWriter();
    using var rejections = new StringWriter();
    Console.SetOut(signatures);
    Console.SetError(rejections);
    if (cli(["list", input]) != 0) throw new InvalidOperationException("Could not list " + input);
    Console.SetOut(TextWriter.Null);
    var accepted = signatures.ToString().Split(Environment.NewLine).Where(line => line.Contains("::"))
        .Where((_, index) => index % step == 0)
        .Where(entry => cli(["extract", input, entry, Path.Combine(artifacts, "probe")]) == 0)
        .Select((entry, index) => new Request(input, entry, Path.Combine(outputs, index.ToString("D4")), "scalar"))
        .ToArray();
    if (accepted.Length == 0) throw new InvalidOperationException("No selected method extracts from " + input);
    File.WriteAllText(selected, JsonSerializer.Serialize(accepted, JsonSerializerOptions.Web));
}

static void Measure(string workload, string build, string requestFile)
{
    var requests = ReadRequests(requestFile);
    var report = Console.Out;
    using var errors = new StringWriter();
    Console.SetOut(TextWriter.Null);
    Console.SetError(errors);
    Func<string[], int>? cli = null;
    // Outside the cold workload, loading and compiling the extractor is not part of the measured extraction.
    if (workload != "cold") Extract();
    GC.Collect();
    GC.WaitForPendingFinalizers();
    var (cpu, allocated, gen2) =
        (Environment.CpuUsage.TotalTime, GC.GetTotalAllocatedBytes(precise: true), GC.CollectionCount(2));
    Extract();
    var cost = new Cost((Environment.CpuUsage.TotalTime - cpu).TotalMilliseconds,
        GC.GetTotalAllocatedBytes(precise: true) - allocated, GC.CollectionCount(2) - gen2);
    report.WriteLine(JsonSerializer.Serialize(cost));

    void Extract()
    {
        cli ??= Load(build);
        if (workload == "batch") Require(cli(["generated-extraction-batch", "extract", requestFile]));
        else
            foreach (var request in requests)
                Require(cli(["extract", request.Assembly, request.Entry, request.Output, request.Profile]));
    }

    void Require(int exitCode)
    {
        if (exitCode != 0) throw new InvalidOperationException("Extraction failed: " + errors);
    }
}

static Func<string[], int> Load(string build) =>
    Assembly.LoadFrom(build).EntryPoint!.CreateDelegate<Func<string[], int>>();

static Request[] ReadRequests(string path) =>
    JsonSerializer.Deserialize<Request[]>(File.ReadAllText(path), JsonSerializerOptions.Web)!;

static bool Count(string text, int maximum, out int value) =>
    int.TryParse(text, NumberStyles.None, CultureInfo.InvariantCulture, out value) && value >= 1 && value <= maximum;

static string Source([CallerFilePath] string path = "") => path;

/// <summary>One entry of the CLI's extraction batch file.</summary>
sealed record Request(string Assembly, string Entry, string Output, string Profile);

/// <summary>What a measured extraction cost its process; allocations are in bytes.</summary>
sealed record Cost(double CpuMs, long Allocated, int Gen2);
