#!/usr/bin/env dotnet
#:property PublishAot=false
#:include ../scripts/Verification/Verification.cs
#:include ../scripts/Checking/DeepChecks.cs
#:include ../scripts/Checking/FailureReports.cs
#:include ../scripts/Checking/LeanDiagnostics.cs
#:include ../scripts/Checking/BindingImage.cs
#:include ../scripts/Checking/DeepCheckInputs.cs
#:include StableNames.cs

using System.Security.Cryptography;
using System.Text.Json;

// The methods extracted for the admitted entries of the examples assembly under each CI profile, against a
// checked-in baseline. A baseline method still in the assembly but no longer extracted fails, even when no proof of it
// runs. Gains and removed methods are reported, and a gain is not protected until --update records it.
const string Usage = "Usage: ExampleAdmission.cs [--update] [--baseline baseline.txt] [--reuse-report]";
const string UpdateCommand = "dotnet run --file Tests/ExampleAdmission.cs -- --update";
var baselinePath = At("Tests/ExampleAdmissionBaseline.txt");
bool update = false, reuse = false;
for (var index = 0; index < args.Length; index++)
    switch (args[index])
    {
        case "--update": update = true; break;
        // The gate's own tests compare existing reports with altered baselines.
        case "--reuse-report": reuse = true; break;
        case "--baseline" when index + 1 < args.Length: baselinePath = Path.GetFullPath(args[++index]); break;
        default: throw new ArgumentException(Usage);
    }
// A report from another extractor describes another extraction.
string ExtractorHash() => Convert.ToHexStringLower(SHA256.HashData(File.ReadAllBytes(ExtractorPath)));
var extractorHash = ExtractorHash();

// The methods extracted for an admission report's admitted entries; one extracted by several entries counts once.
HashSet<string> Extracted(string path, JsonElement report)
{
    if (report.GetProperty("extractorSha256").GetString() != extractorHash)
        throw new InvalidOperationException($"{path} was written by another extractor.");
    return report.GetProperty("entries").EnumerateArray()
        .Where(entry => entry.GetProperty("status").GetString() == "admitted")
        .SelectMany(entry => entry.GetProperty("decodedMethods").EnumerateArray())
        .Select(method => method.GetString()!).ToHashSet(StringComparer.Ordinal);
}
string[] Excess(Dictionary<string, int> counts, Dictionary<string, int> bound) =>
    [.. counts.SelectMany(pair =>
        Enumerable.Repeat(pair.Key, Math.Max(0, pair.Value - bound.GetValueOrDefault(pair.Key))))
        .Order(StringComparer.Ordinal)];

var examplesAssembly = At("Examples/Assembly/bin/Examples.dll");
string[] profiles = ["scalar", "x64-sse42", "x64-v3", "x64-v4", "arm64-advsimd"];
var examplesDirectory = At("artifacts/ExampleAdmission");
Directory.CreateDirectory(examplesDirectory);
var listing = Run(["dotnet", ExtractorPath, "list", examplesAssembly]).Split('\n')
    .Select(line => line.Trim()).ToArray();
var header = listing.FirstOrDefault(line => line.StartsWith("Methods in ", StringComparison.Ordinal)) ??
    throw new InvalidDataException("leancil list printed no method count for " + examplesAssembly);
var listedCount = int.Parse(header[(header.LastIndexOf('(') + 1)..header.LastIndexOf(')')],
    System.Globalization.CultureInfo.InvariantCulture);
var methods = listing.Where(line => line.Contains("::", StringComparison.Ordinal)).ToArray();
if (methods.Length != listedCount)
    throw new InvalidDataException($"leancil list counted {listedCount} methods of {examplesAssembly} but printed " +
        $"{methods.Length}.");
// The runs only read the built extractor, so they run at once; one rebuilt meanwhile would mix two extractions.
var reports = await Task.WhenAll(profiles.Select(profile => Task.Run(() =>
{
    var output = Path.Combine(examplesDirectory, profile + "-blockers.json");
    if (reuse) return (Profile: profile, Path: output);
    var manifest = Path.Combine(examplesDirectory, profile + "-manifest.json");
    File.WriteAllText(manifest, JsonSerializer.Serialize(new
    {
        entries = methods.Select(signature => new { signature, profile })
    }));
    Run(["dotnet", ExtractorPath, "blockers", examplesAssembly, "--manifest", manifest, "--output", output]);
    return (Profile: profile, Path: output);
})));
if (ExtractorHash() != extractorHash)
    throw new InvalidOperationException("The extractor changed while the examples' admission ran.");

string[] everyProfile =
[
    "System.Void Examples.Arithmetic::Mutate(System.UInt64&)",
    "System.Int32 Examples.Capabilities::Endian()",
    "System.ReadOnlySpan`1<System.Byte> Examples.StaticSpans::get_Lookup()",
    "System.ReadOnlySpan`1<System.UInt32> Examples.SpanTables::get_Words()",
    "System.ReadOnlySpan`1<System.UInt64> Examples.SpanTables::get_Powers()"
];
const string avx2And = "System.UInt64 Examples.DivisionIntrinsics::And(System.UInt64,System.UInt64)";
var extracted = new List<string>();
var folds = new SortedSet<string>(StringComparer.Ordinal);
foreach (var (profile, path) in reports)
{
    using var report = JsonDocument.Parse(File.ReadAllText(path));
    var names = Extracted(path, report.RootElement);
    CheckFolds(profile, report.RootElement);
    // A generated method counts toward its source method.
    extracted.AddRange(names.Select(name => profile + " " + StableNames.Of(name)));
    Console.WriteLine($"{profile}: {names.Count} methods extracted for the admitted entries among the " +
        $"{methods.Length} methods of the examples assembly.");
    foreach (var example in everyProfile)
        if (!names.Contains(example))
            throw new InvalidOperationException($"{example} is not extracted in {path}.");
    if (profile == "x64-v3" && !names.Contains(avx2And))
        throw new InvalidOperationException($"{avx2And} must be extracted under {profile} in {path}.");
}
File.WriteAllLines(Path.Combine(examplesDirectory, "folded-throws.tsv"), folds);
Console.WriteLine($"PASS {folds.Count} folded construction sites counted by profile");
Console.WriteLine("PASS field sites and Mutate are extracted under every profile and Avx2.And under x64-v3");
var current = extracted.Order(StringComparer.Ordinal).ToArray();
var baseline = File.Exists(baselinePath) ? File.ReadAllLines(baselinePath).Where(line => line.Length != 0) : [];
var currentCounts = StableNames.Counts(current);
var baselineCounts = StableNames.Counts(baseline);
var presentByProfile = StableNames.Counts(profiles.SelectMany(profile =>
    methods.Select(method => profile + " " + StableNames.Of(method))));
var missing = Excess(baselineCounts, currentCounts);
// Only fail on methods that still exist in Examples.dll and regressed; removed methods and gains are reported.
var lost = missing.Where(entry => presentByProfile.ContainsKey(entry)).ToArray();
var removed = missing.Where(entry => !presentByProfile.ContainsKey(entry)).ToArray();
var added = Excess(currentCounts, baselineCounts);
string[] summary =
[
    "# Admission of the examples assembly", "",
    "A method counts once under each profile that extracts it. Only lost methods fail.", "",
    $"{current.Length} extracted. Since the baseline: {lost.Length} lost, {added.Length} gained, " +
        $"{removed.Length} removed from the assembly.", "",
    .. StableNames.Listed("Lost methods:", lost),
    .. StableNames.Listed("Gained methods:", added),
    .. StableNames.Listed("Removed methods:", removed)
];
// Reused reports check an altered baseline, so they must not replace the real scan's summary.
File.WriteAllLines(Path.Combine(examplesDirectory, reuse ? "summary-check.md" : "summary.md"), summary);
if (Environment.GetEnvironmentVariable("GITHUB_STEP_SUMMARY") is { Length: > 0 } stepSummary && !reuse)
    File.AppendAllLines(stepSummary, summary);
Console.WriteLine(string.Join('\n', summary));
if (lost.Length != 0)
    throw new InvalidOperationException($"Methods listed in {baselinePath} are no longer extracted:\n" +
        string.Join('\n', lost));
if (update)
{
    File.WriteAllText(baselinePath, string.Concat(current.Select(method => method + "\n")));
    Console.WriteLine($"Recorded {added.Length} additions and {removed.Length} removals in {baselinePath}.");
    return;
}
if (added.Length != 0 || removed.Length != 0)
    Console.WriteLine($"NOTE {baselinePath}: {added.Length} newly extracted and {removed.Length} removed methods " +
        $"(refresh with `{UpdateCommand}`).");
Console.WriteLine($"PASS example admission: {current.Length} methods extracted across the profiles with no " +
    $"regressions, {added.Length} gained and {removed.Length} removed since the baseline");

void CheckFolds(string profile, JsonElement report)
{
    const string divide = "System.Void Examples.Throws::ThrowDivideByZero()";
    const string quotient = "System.UInt32 Examples.Throws::Quotient(System.UInt32,System.UInt32)";
    const string conditional = "System.UInt32 Examples.ExceptionDocumentation::Profile(System.UInt32)";
    const string percent = "System.UInt32 Examples.Throws::Percent(System.UInt32)";
    const string rent = "Examples.PooledItem Examples.ItemPool::Rent()";
    const string returnItem = "System.Void Examples.ItemPool::Return(Examples.PooledItem)";
    const string throwCharacter = "System.Void Examples.Throws::ThrowCharacter(System.Char)";
    var entries = report.GetProperty("entries").EnumerateArray();
    foreach (var entry in entries)
    {
        var admitted = entry.GetProperty("status").GetString() == "admitted";
        var sites = entry.GetProperty("foldedThrows");
        if (sites.GetArrayLength() == 0) continue;
        var methods = entry.GetProperty("decodedMethods").EnumerateArray().Select(m => m.GetString()).ToHashSet();
        foreach (var site in sites.EnumerateArray())
        {
            var method = site.GetProperty("method").GetString();
            var offset = site.GetProperty("ilOffset").GetInt32();
            var constructor = site.GetProperty("constructor").GetString();
            var kind = site.GetProperty("alwaysReadsResource").GetBoolean() ? "always" : "other";
            if (!admitted || !methods.Contains(method) || offset < 0)
                throw new InvalidDataException($"Fold outside the extracted methods at {site}.");
            folds.Add($"{kind}\t{profile}\t{method}\tIL_{offset:x4}\t{constructor}");
        }
    }

    JsonElement[] Sites(string signature)
    {
        var entry = entries.Single(entry => entry.GetProperty("signature").GetString() == signature);
        if (entry.GetProperty("status").GetString() != "admitted")
            throw new InvalidOperationException($"{signature} was refused on {profile}.");
        return [.. entry.GetProperty("foldedThrows").EnumerateArray()];
    }

    var helper = Sites(quotient).Single();
    if (helper.GetProperty("method").GetString() != divide || helper.GetProperty("ilOffset").GetInt32() != 0 ||
        helper.GetProperty("constructor").GetString() != "System.Void System.DivideByZeroException::.ctor()" ||
        !helper.GetProperty("alwaysReadsResource").GetBoolean())
        throw new InvalidOperationException($"Missing the helper's default message in {quotient} on {profile}.");
    var live = profile is "x64-v3" or "x64-v4";
    var guarded = Sites(conditional);
    if (guarded.Length != (live ? 1 : 0) || guarded.Any(site => !site.GetProperty("alwaysReadsResource").GetBoolean()))
        throw new InvalidOperationException($"Wrong conditional parameter-name fold on {profile}.");
    void CheckMessageSites(string signature, int count)
    {
        var sites = Sites(signature);
        var offsets = sites.Select(site => site.GetProperty("ilOffset").GetInt32());
        if (sites.Length != count || offsets.Distinct().Count() != count ||
            sites.Any(site => site.GetProperty("method").GetString() != signature ||
                site.GetProperty("alwaysReadsResource").GetBoolean()))
            throw new InvalidOperationException($"Wrong folded constructors in {signature} on {profile}.");
    }

    // Percent binds on its own. Rent, the interpolated ThrowCharacter and both overloads in Return bind as part of a
    // package on the supported x64 image.
    var unbound = profile == "arm64-advsimd" ? 1 : 0;
    CheckMessageSites(percent, unbound);
    CheckMessageSites(rent, unbound);
    CheckMessageSites(returnItem, 2 * unbound);
    CheckMessageSites(throwCharacter, unbound);
}
