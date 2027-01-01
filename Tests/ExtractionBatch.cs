#!/usr/bin/env dotnet
#:property PublishAot=false
#:package Mono.Cecil
#:include ../scripts/Verification/Verification.cs
#:include ../scripts/Checking/DeepChecks.cs
#:include ../scripts/Checking/FailureReports.cs
#:include ../scripts/Checking/BindingImage.cs
#:include ../scripts/Checking/DeepCheckInputs.cs
#:include ../scripts/Checking/BatchVerification.cs
#:include ../scripts/Consumer/ConsumerVerification.cs
#:include ../scripts/Checking/LeanDiagnostics.cs
#:include DirectoryLinks.cs

using System.Text.Json;
using Mono.Cecil;

var root = At("artifacts/ExtractionBatch");
Directory.CreateDirectory(root);
var assembly = At("Examples/Assembly/bin/Examples.dll");
var modified = Path.Combine(root, "Modified.dll");
using (var module = ModuleDefinition.ReadModule(assembly))
{
    var arithmetic = module.GetType("Examples.Arithmetic");
    arithmetic.Methods.Single(method => method.Name == "Add").Name = "OriginalAdd";
    arithmetic.Methods.Single(method => method.Name == "WrongAdd").Name = "Add";
    module.Write(modified);
}
var requests = new[]
{
    new Request(assembly, "Examples", "GenericMethods::Repeated(ulong)", Path.Combine(root, "Generic"), "scalar"),
    new Request(modified, "Examples", "Arithmetic::Add(ulong,ulong)", Path.Combine(root, "Modified"), "scalar"),
    new Request(assembly, "Examples", "GenericMethods::Repeated(ulong)", Path.Combine(root, "Arm"), "arm64-advsimd"),
    new Request(assembly, "Examples", "GenericMethods::Repeated(ulong)", Path.Combine(root, "Repeated"), "scalar"),
    new Request(assembly, "Examples", "Arithmetic::Add(ulong,ulong)", Path.Combine(root, "Original"), "x64-sse42"),
    new Request(assembly, "Examples", "Capabilities::Flags()", Path.Combine(root, "ScalarFlags"), "scalar"),
    new Request(assembly, "Examples", "Capabilities::Flags()", Path.Combine(root, "X64Flags"), "x64-v3"),
    new Request(assembly, "Examples", "Loops::Countdown(uint)", Path.Combine(root, "Loop"), "scalar"),
    new Request(assembly, "Examples", "StaticValues::One()", Path.Combine(root, "Static"), "scalar",
        ["Examples.Word256"])
};
var originals = new List<SortedDictionary<string, string>>();
foreach (var request in requests)
{
    Run([.. Extract("extract", request.Assembly, request.Identity, request.Entry, request.Output, request.Profile),
        .. (request.InitializedTypes ?? []).SelectMany(type => new[] { "--assume-initialized", type })]);
    originals.Add(CacheFiles(request.Output));
}
Batch("extract", requests);
for (var index = 0; index < requests.Length; index++)
    Require(Same(originals[index], CacheFiles(requests[index].Output)), "Batched extraction differs from direct output");
Batch("check", requests);
Reject("check", [requests[^1] with { InitializedTypes = ["Examples.InitializedTypes"] }], "assumptions differ");
Reject("extract", [requests[^1] with { InitializedTypes = null }], "requires --assume-initialized");
Batch("extract", [requests[^1]]);
Require(File.Exists(Path.Combine(requests[0].Output, "Symbols.lean")), "Expected matching PDB symbols");
Require(!File.Exists(Path.Combine(requests[1].Output, "Symbols.lean")), "Symbols leaked into another DLL");
Console.WriteLine("PASS mixed DLLs, profiles, repeated generic specialization and symbol identities match direct extraction");

// Two extractions of one input, in separate processes and separate directories, write the same bytes in every file.
// A batch in the opposite request order and a reversed --assume-initialized list must not change any file either.
var determinism = Path.Combine(root, "Determinism");
Request[] repeated =
[
    .. requests,
    new(assembly, "Examples", "GenericLayouts::Create(ulong,ulong)", "", "scalar"),
    new(assembly, "Examples", "GenericLayouts::Nested(uint,uint)", "", "x64-v3"),
    requests[^1] with { InitializedTypes = ["Examples.Word256", "Examples.InitializedTypes"] }
];
if (Directory.Exists(determinism)) Directory.Delete(determinism, recursive: true);
Request[] RunOf(string name, Func<Request, string[]?> initialized) => [.. repeated.Select((request, index) =>
    request with { Output = Path.Combine(determinism, name + "-" + index), InitializedTypes = initialized(request) })];
var firstRun = RunOf("first", request => request.InitializedTypes);
var secondRun = RunOf("second", request =>
    request.InitializedTypes is { } types ? [.. Enumerable.Reverse(types)] : null);
var batchRun = RunOf("batch", request => request.InitializedTypes);
foreach (var request in firstRun.Concat(secondRun))
    Run([.. Extract("extract", request.Assembly, request.Identity, request.Entry, request.Output, request.Profile),
        .. (request.InitializedTypes ?? []).SelectMany(type => new[] { "--assume-initialized", type })]);
Batch("extract", [.. Enumerable.Reverse(batchRun)]);
string[] writtenFiles = ["Extracted.lean", "Symbols.lean", "identity.json"];
for (var index = 0; index < repeated.Length; index++)
{
    var context = repeated[index].Entry + " (" + repeated[index].Profile + ")";
    var (first, second, batched) = (firstRun[index].Output, secondRun[index].Output, batchRun[index].Output);
    Require(FirstDifference(first, second) is null,
        "Two extractions of " + context + " differ: " + FirstDifference(first, second));
    Require(FirstDifference(first, batched) is null,
        "A reversed batch of " + context + " differs: " + FirstDifference(first, batched));
    var files = Directory.GetFiles(first).Select(path => Path.GetFileName(path)).ToArray();
    Require(files.Contains("Extracted.lean") && files.Contains("identity.json") && files.All(writtenFiles.Contains),
        "An extraction of " + context + " wrote unexpected files: " + string.Join(", ", files));
    // The consumer path splits Extracted.lean into content-addressed components, so equal text must split alike.
    var (left, right) = (SplitExtractionComponents(File.ReadAllText(Path.Combine(first, "Extracted.lean"))),
        SplitExtractionComponents(File.ReadAllText(Path.Combine(second, "Extracted.lean"))));
    Require(left.Aggregate == right.Aggregate && left.Sources.Count == right.Sources.Count &&
        left.Sources.All(pair => right.Sources.TryGetValue(pair.Key, out var text) && text == pair.Value),
        "Components of " + context + " differ between two extractions");
}
Console.WriteLine("PASS repeated, reversed-batch and reordered-assumption extractions write identical " +
    "files and components");

var generated = Path.Combine(requests[0].Output, "Extracted.lean");
var source = File.ReadAllText(generated);
File.AppendAllText(generated, "\n-- tampered\n");
Reject("check", requests, "differs from regenerated CIL");
File.WriteAllText(generated, source);
var originalAssembly = File.ReadAllBytes(modified);
File.Copy(assembly, modified, overwrite: true);
Reject("check", requests, "assembly has changed since extraction");
File.WriteAllBytes(modified, originalAssembly);
Batch("check", requests);
Console.WriteLine("PASS final check reloads DLLs and rejects changed source and assembly bytes");

var duplicates = requests.Select(request => request with { Output = Path.Combine(root, "Duplicate") }).ToArray();
Reject("extract", duplicates, "outputs must be distinct");
Reject("extract", [duplicates[0], duplicates[1] with { Output = duplicates[0].Output + Path.DirectorySeparatorChar }],
    "outputs must be distinct");
Require(!File.Exists(Path.Combine(duplicates[0].Output, "identity.json")), "Duplicate output wrote an artifact");
using (var verification = new Program())
{
    var rejected = false;
    try
    {
        verification.VerifyGeneratedBatch(assembly, "Examples",
            [new(requests[0].Entry, "unused.lean", duplicates[0].Output),
                new(requests[1].Entry, "unused.lean", duplicates[0].Output + Path.DirectorySeparatorChar)]);
    }
    catch (ArgumentException error) when (error.Message == "Batch outputs must be distinct")
    {
        rejected = true;
    }
    Require(rejected, "Generated verification accepted aliased output directories");
}
// Two requests writing one directory, one through a link, would overwrite each other's extraction.
var throughLink = Path.Combine(Path.GetTempPath(), "leancil-batch-link-" + Guid.NewGuid().ToString("N"));
if (TryLinkDirectory(throughLink, root))
{
    try
    {
        var linked = Path.Combine(throughLink, Path.GetFileName(duplicates[0].Output));
        Reject("extract", [duplicates[0], duplicates[1] with { Output = linked }], "outputs must be distinct");
        using var verification = new Program();
        var rejected = false;
        try
        {
            verification.VerifyGeneratedBatch(assembly, "Examples",
                [new(requests[0].Entry, "unused.lean", duplicates[0].Output),
                    new(requests[1].Entry, "unused.lean", linked)]);
        }
        catch (ArgumentException error) when (error.Message == "Batch outputs must be distinct")
        {
            rejected = true;
        }
        Require(rejected, "Generated verification accepted an output reached through a link");
    }
    finally { Directory.Delete(throughLink); }
}
else Console.WriteLine("SKIP batch outputs through a link: no directory link or junction could be made");
var invalid = requests[0] with { Entry = "Missing::Method()", Output = Path.Combine(root, "Invalid") };
var never = requests[0] with { Output = Path.Combine(root, "Never") };
Reject("extract", [requests[0], invalid, never], "Missing::Method()");
Require(!File.Exists(Path.Combine(never.Output, "identity.json")), "Batch continued after failed request");
var commands = Execute(["dotnet", ExtractorPath, "generated-extraction-batch", "verify", "missing.json"]);
Require(commands.Code != 0 && commands.Output.Contains("extract|check", StringComparison.Ordinal),
    "Batch accepted an unrelated command");
Console.WriteLine("PASS duplicate outputs, unsupported command and failing middle request reject the batch");

// Given a rejections file, one batch reports each rejected request as a batch holding only that request does, and
// extracts the others as if none had been rejected. Every request after the first reuses the pinned assembly.
var rejections = Path.Combine(root, "rejections.json");
Request[] mixed =
[
    .. new[] { "Missing::Method()", "StaticValues::One()", "GenericMethods::Repeated(ulong)", "StaticValues::Min()",
        "Loops::Countdown(uint)" }.Select((entry, index) =>
            new Request(assembly, "Examples", entry, Path.Combine(root, "Mixed-" + index), "scalar"))
];
foreach (var request in mixed)
    if (Directory.Exists(request.Output)) Directory.Delete(request.Output, recursive: true);
File.Delete(rejections);
var reported = Invoke("extract", mixed, rejections);
Require(reported.Code != 0, "A batch with rejected requests succeeded");
var failures = JsonSerializer.Deserialize<Program.ExtractionRejection?[]>(File.ReadAllText(rejections))!;
var diagnostics = failures.Select(failure => failure?.message).ToArray();
Require(failures[0] is { unsupportedRequest: null }, "A missing method was reported as unsupported CIL");
Require(diagnostics.Length == mixed.Length && diagnostics.Count(diagnostic => diagnostic is null) == 2 &&
    reported.Stderr == string.Concat(diagnostics), "The rejections do not match the requests:\n" + reported.Output);
for (var index = 0; index < mixed.Length; index++)
{
    var alone = Invoke("extract", [mixed[index] with { Output = Path.Combine(root, "Alone-" + index) }]);
    Require((alone.Code == 0) == diagnostics[index] is null && alone.Stderr == (diagnostics[index] ?? ""),
        mixed[index].Entry + " was reported differently in a batch:\n" + diagnostics[index] + "\n" + alone.Stderr);
    if (alone.Code == 0)
        Require(Same(CacheFiles(Path.Combine(root, "Alone-" + index)), CacheFiles(mixed[index].Output)),
            mixed[index].Entry + " was extracted differently after a rejected request");
}
// The file still lists the rejections above, which a caller would read as those of the next batch.
Require(Invoke("extract", [mixed[2], mixed[4]], rejections).Code == 0 && !File.Exists(rejections),
    "A batch without rejected requests reported one");
Require(Invoke("check", [mixed[2]], rejections).Code != 0, "A check request accepted a rejections file");
Console.WriteLine("PASS one batch reports every rejected request and extracts the others");

// An output deliberately overlaps its input: the final freshness check must reject cached bytes.
var collision = Path.Combine(root, "Collision");
Directory.CreateDirectory(collision);
var collidingAssembly = Path.Combine(collision, "identity.json");
File.Copy(assembly, collidingAssembly, overwrite: true);
Reject("extract", [requests[0] with { Assembly = collidingAssembly, Output = collision }],
    "Extraction batch input changed");
// Rejections from a batch whose input changed describe inputs that no longer exist, so none are reported.
File.Copy(assembly, collidingAssembly, overwrite: true);
File.WriteAllText(rejections, "[null, null]");
var stale = Invoke("extract", [mixed[0], requests[0] with { Assembly = collidingAssembly, Output = collision }],
    rejections);
Require(stale.Code != 0 && stale.Output.Contains("Extraction batch input changed", StringComparison.Ordinal) &&
    !File.Exists(rejections), "A batch reported rejections from changed inputs:\n" + stale.Output);
var profileDirectory = Path.Combine(root, "ProfileCollision");
Directory.CreateDirectory(profileDirectory);
var profilePath = Path.Combine(profileDirectory, "Extracted.lean");
var identity = JsonSerializer.Deserialize<JsonElement>(File.ReadAllText(Path.Combine(requests[0].Output, "identity.json")));
File.WriteAllText(profilePath, JsonSerializer.Serialize(identity.GetProperty("profile").EnumerateObject()
    .ToDictionary(property => JsonNamingPolicy.CamelCase.ConvertName(property.Name), property => property.Value)));
Reject("extract", [requests[0] with { Profile = "@" + profilePath, Output = profileDirectory }],
    "Extraction batch input changed");
Console.WriteLine("PASS changed cached assembly and profile inputs reject batch completion");

void Batch(string mode, Request[] batch)
{
    var result = Invoke(mode, batch);
    Require(result.Code == 0, result.Output);
}

void Reject(string mode, Request[] batch, string expected)
{
    var result = Invoke(mode, batch);
    Require(result.Code != 0 && result.Output.Contains(expected, StringComparison.Ordinal),
        "Expected rejection containing " + expected + "\n" + result.Output);
}

(int Code, string Output, string Stdout, string Stderr) Invoke(string mode, Request[] batch, string? rejections = null)
{
    var path = Path.Combine(root, "requests.json");
    File.WriteAllText(path, JsonSerializer.Serialize(batch));
    string[] command = ["dotnet", ExtractorPath, "generated-extraction-batch", mode, path];
    return Execute(rejections is null ? command : [.. command, rejections]);
}

static void Require(bool condition, string message)
{
    if (!condition) throw new InvalidOperationException(message);
}

sealed record Request(string Assembly, string Identity, string Entry, string Output, string Profile,
    string[]? InitializedTypes = null);
