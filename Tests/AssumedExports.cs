#!/usr/bin/env dotnet
#:property PublishAot=false
#:include ../scripts/Verification/Verification.cs
#:include ../scripts/Checking/DeepChecks.cs
#:include ../scripts/Checking/FailureReports.cs
#:include ../scripts/Checking/LeanDiagnostics.cs
#:include ../scripts/Checking/BindingImage.cs
#:include ../scripts/Checking/DeepCheckInputs.cs
#:include ContractSidecars.cs

using System.Text.Json;
using System.Text.Json.Nodes;

// A library method whose body reaches a P/Invoke, or an admitted managed method, exports its contract as a stated
// assumption; callers verify
// conditionally on it, directly, through a gate and through a proved export, and every report names it.
var root = At("artifacts/AssumedExports-" + Guid.NewGuid().ToString("N"));
Directory.CreateDirectory(root);
string[] cli = ["dotnet", ExtractorPath];
var revision = Run(["git", "rev-parse", "HEAD"], Root).Trim();
string Project(string name, string? reference, string source)
{
    var directory = Path.Combine(root, name);
    Directory.CreateDirectory(directory);
    File.WriteAllText(Path.Combine(directory, name + ".csproj"),
        "<Project Sdk=\"Microsoft.NET.Sdk\"><PropertyGroup><TargetFramework>net11.0</TargetFramework>" +
        "<AssemblyName>AssumedFixture." + name + "</AssemblyName><Optimize>true</Optimize>" +
        "<AllowUnsafeBlocks>true</AllowUnsafeBlocks></PropertyGroup>" +
        (reference is null ? "" : "<ItemGroup><ProjectReference Include=\"../" + reference + "/" + reference +
            ".csproj\" /></ItemGroup>") + "</Project>");
    File.WriteAllText(Path.Combine(directory, name + ".cs"), source);
    return directory;
}
var library = Project("Lib", null, """
using System.Runtime.InteropServices;
namespace AssumedFixture;
public static partial class Accelerators
{
    public static ulong AddOne(ulong value) => native_add_one(value);
    public static ulong AddOneGenerated(ulong value) => generated_add_one(value);
    public static ulong Managed(ulong value) => value + Ones[0];
    public static ulong Stateful(ulong value) => value + _offset;
    public static ulong External(ulong value) => value + (ulong)System.Environment.TickCount64;
    public static void Copy(System.ReadOnlySpan<byte> source, System.Span<byte> target) => source.CopyTo(target);
    public static void CopyGeneric<T>(System.ReadOnlySpan<T> source, System.Span<T> target) => source.CopyTo(target);
    static ulong _offset;
    static System.ReadOnlySpan<ulong> Ones => [1];
    public static unsafe ulong AddressOnly(ulong value)
    {
        delegate*<ulong, ulong> native = &native_add_one;
        return native == null ? 0 : value + 1;
    }
    [DllImport("__Internal")] static extern ulong native_add_one(ulong value);
    [LibraryImport("__Internal")] private static partial ulong generated_add_one(ulong value);
}
""");
var app = Project("App", "Lib", """
namespace AssumedFixture;
public static class Application
{
    public static ulong Entry(ulong value) => Accelerators.AddOne(value);
    public static ulong Generated(ulong value) => Accelerators.AddOneGenerated(value);
    public static ulong ManagedEntry(ulong value) => Accelerators.Managed(value);
    public static void CopyEntry(System.ReadOnlySpan<byte> source, System.Span<byte> target) =>
        Accelerators.Copy(source, target);
    public static void CopyGenericEntry(System.ReadOnlySpan<byte> source, System.Span<byte> target) =>
        Accelerators.CopyGeneric(source, target);
}
""");
var middle = Project("Mid", "Lib", """
namespace AssumedFixture;
public static class Middle
{
    public static ulong AddOne(ulong value) => Accelerators.AddOne(value);
}
""");
var top = Project("Top", "Mid", """
namespace AssumedFixture;
public static class Top
{
    public static ulong Entry(ulong value) => Middle.AddOne(value);
}
""");
Run(["dotnet", "build", Path.Combine(app, "App.csproj"), "-c", "Release"]);
Run(["dotnet", "build", Path.Combine(top, "Top.csproj"), "-c", "Release"]);
var dll = Path.Combine(library, "bin/AssumedFixture.Lib.dll");
var appDll = Path.Combine(app, "bin/AssumedFixture.App.dll");
string Package(string name, params string[] modules)
{
    var directory = Path.Combine(root, name);
    Directory.CreateDirectory(directory);
    File.Copy(At("lean-toolchain"), Path.Combine(directory, "lean-toolchain"));
    File.WriteAllText(Path.Combine(directory, "lakefile.toml"), "name = \"" + name.ToLowerInvariant() + "\"\n" +
        "[[require]]\nname = \"leancil\"\ngit = " + JsonSerializer.Serialize(Root.Replace('\\', '/')) +
        "\nrev = \"" + revision + "\"\n" +
        string.Join("", modules.Select(module => "[[lean_lib]]\nname = \"" + module + "\"\n")));
    Run(["lake", "update"], directory);
    return directory;
}
var producer = Package("Producer", "PublishedAccelerators");
var consumer = Package("Consumer", "CallerProof", "SpanCallerProof");
var midPackage = Package("MidPackage", "MidPublished", "CallerProof");
var contractSource = Path.Combine(producer, "PublishedAccelerators.lean");
File.Copy(At("Tests/ContractImports/ImportFixture.lean"), contractSource);
File.Copy(At("Tests/ContractImports/Caller.lean"), Path.Combine(consumer, "CallerProof.lean"));
File.Copy(At("Tests/ContractImports/SpanCallerProof.lean"), Path.Combine(consumer, "SpanCallerProof.lean"));
File.Copy(At("Tests/ContractImports/Caller.lean"), Path.Combine(midPackage, "CallerProof.lean"));
File.WriteAllText(Path.Combine(midPackage, "MidPublished.lean"), "import PublishedAccelerators\n");

const string Assumption = "AddOne calls the native add_one routine, whose result is its argument plus one.";
var manifest = Path.Combine(root, "export.json");
var sidecar = Path.Combine(root, "AssumedFixture.Lib.leancil.contracts");
object Assumed(string method, string? artifact = null, string? theorem = null) => artifact is null && theorem is null
    ? new { method, contract = "ImportFixture.addOne", assumption = Assumption,
        profiles = new[] { new { profile = "scalar" } } }
    : new { method, contract = "ImportFixture.addOne", assumption = Assumption,
        profiles = new[] { new { profile = "scalar" } }, artifact, theorem };
void Manifest(params object[] exports) => File.WriteAllText(manifest, JsonSerializer.Serialize(new
{
    schema = 1, assembly = dll, proofRoot = producer,
    @interface = new[] { new { module = "PublishedAccelerators", source = contractSource } }, exports
}));
void RejectExport(string marker, params string[] options)
{
    var result = Execute([.. cli, "export-contracts", manifest, "--output", sidecar, .. options]);
    if (result.Code != 1 || !result.Output.Contains(marker, StringComparison.Ordinal) || File.Exists(sidecar))
        throw new InvalidOperationException("An invalid assumed export was published: " + result.Output);
}
Manifest(Assumed("AssumedFixture.Accelerators::Stateful(ulong)"));
RejectExport("Unsupported static field load");
Manifest(Assumed("AssumedFixture.Accelerators::External(ulong)"));
RejectExport("reaches a P/Invoke or is admitted under its profile");
Manifest(Assumed("AssumedFixture.Accelerators::AddressOnly(ulong)"));
RejectExport("reaches a P/Invoke or is admitted under its profile");
Manifest(Assumed("AssumedFixture.Accelerators::AddOne(ulong)", artifact: "Artifact", theorem: "Proof.correctness"));
RejectExport("cannot also specify artifact, theorem");
Manifest(Assumed("AssumedFixture.Accelerators::AddOne(ulong)"));
RejectExport("A source bundle cannot carry assumed exports", "--bundle", Path.Combine(root, "Bundles"));
Console.WriteLine("PASS a managed method that reads statics, is not admitted or only takes a P/Invoke's address, an " +
    "assumption with a proof artifact and a bundled assumption reject");

Manifest(Assumed("AssumedFixture.Accelerators::AddOne(ulong)"),
    Assumed("AssumedFixture.Accelerators::AddOneGenerated(ulong)"), Assumed("AssumedFixture.Accelerators::Managed(ulong)"));
var exported = Execute([.. cli, "export-contracts", manifest, "--output", sidecar]);
if (exported.Code != 0 || !exported.Output.Contains("Assumed without proof:", StringComparison.Ordinal))
    throw new InvalidOperationException("Assumed exports were not published: " + exported.Output);
var original = File.ReadAllText(sidecar);
var published = JsonNode.Parse(original)!.AsObject();
var certifications = published["certifications"]!.AsArray();
if (certifications.Count != 3 || certifications.Any(record =>
        record!["assumption"]?.GetValue<string>() != Assumption || record.AsObject().ContainsKey("theorem") ||
        record.AsObject().ContainsKey("statement") || record["staticIdentities"]!.AsArray().Count != 0) ||
    published["exports"]!.AsArray().Any(export => export!["kind"]!.GetValue<string>() != "method" ||
        export.AsObject().ContainsKey("initializationAssumptions")))
    throw new InvalidOperationException("Assumed certifications were not recorded without a theorem: " + original);
Console.WriteLine("PASS DllImport, LibraryImport and admitted managed methods export assumed certifications with no theorem or statics");

var interfaceDigest = published["interfaceDigest"]!.GetValue<string>();
string[] Import(string contracts, string assembly, string digest)
{
    var name = Path.GetFileNameWithoutExtension(assembly);
    return ["--import", contracts, "--import-implementation", name + "=" + assembly,
        "--import-sha256", name + "=" + Sha(assembly), "--import-interface-sha256", name + "=" + digest];
}
string[] Imports(string? digest = null) => Import(sidecar, dll, digest ?? interfaceDigest);
string[] Extract(string method, string output, string? digest = null) =>
    [.. cli, "extract", appDll, "AssumedFixture.Application::" + method + "(ulong)", output, .. Imports(digest)];
var caller = Path.Combine(root, "CallerArtifact");
Run(Extract("Entry", caller));
Run(Extract("Generated", Path.Combine(root, "GeneratedArtifact")));
var managedCaller = Path.Combine(root, "ManagedArtifact");
Run(Extract("ManagedEntry", managedCaller));
var verified = Execute([.. cli, "verify", caller, "--proof", Path.Combine(consumer, "CallerProof.lean"),
    "--proof-root", consumer]);
var addOne = certifications[0]!["identity"]!.GetValue<string>();
var libraryIdentity = published["assemblyIdentity"]!.GetValue<string>();
// The report names the assumed AddOne at the top, on the import that reaches it and on Lib's graph node.
void RequireAssumedReport(string output, string? text, bool direct = true)
{
    var report = JsonDocument.Parse(File.ReadAllText(Path.Combine(output, "verified.json"))).RootElement;
    var import = report.GetProperty("imports").EnumerateArray().Single();
    var node = report.GetProperty("contractDependencies").EnumerateArray()
        .Single(item => item.GetProperty("assemblyIdentity").GetString() == libraryIdentity);
    bool NamesAddOne(JsonElement owner) =>
        owner.GetProperty("assumedContracts").EnumerateArray().Single() is var item &&
        item.GetProperty("assemblyIdentity").GetString() == libraryIdentity &&
        item.GetProperty("identity").GetString() == addOne && item.GetProperty("assumption").GetString() == Assumption;
    if (!NamesAddOne(report) || !NamesAddOne(import) || !NamesAddOne(node) ||
        import.GetProperty("acceptedVia").GetString() != "assumed-contract" ||
        node.GetProperty("acceptedVia").GetString() != "assumed-contract" ||
        !node.GetProperty("deploymentObligation").GetString()!.Contains("No proof covers", StringComparison.Ordinal) ||
        (direct ? import.GetProperty("assumption").GetString() != Assumption ||
            import.TryGetProperty("certificationTheorem", out var theorem) && theorem.ValueKind != JsonValueKind.Null
            : import.GetProperty("assumption").ValueKind != JsonValueKind.Null ||
            import.GetProperty("certificationTheorem").ValueKind != JsonValueKind.String) ||
        !import.GetProperty("deploymentObligation").GetString()!.Contains("No proof covers",
            StringComparison.Ordinal) ||
        text is not null && (!text.Contains("Verified assuming unproved contracts", StringComparison.Ordinal) ||
            !text.Contains("Imported contract accepted via assumed-contract", StringComparison.Ordinal) ||
            !text.Contains("Assumed without proof: " + addOne, StringComparison.Ordinal) ||
            !text.Contains(Assumption, StringComparison.Ordinal)))
        throw new InvalidOperationException("The report did not name the assumed import: " + report + "\n" + text);
}
if (verified.Code != 0)
    throw new InvalidOperationException("The conditional caller did not verify: " + verified.Output);
RequireAssumedReport(caller, verified.Output);
var managedVerified = Execute([.. cli, "verify", managedCaller, "--proof", Path.Combine(consumer, "CallerProof.lean"),
    "--proof-root", consumer]);
var managed = addOne.Replace("::AddOne(", "::Managed(", StringComparison.Ordinal);
if (managedVerified.Code != 0 ||
    !managedVerified.Output.Contains("Verified assuming unproved contracts", StringComparison.Ordinal) ||
    !managedVerified.Output.Contains("Assumed without proof: " + managed, StringComparison.Ordinal))
    throw new InvalidOperationException("The managed assumed caller did not verify assuming it: " + managedVerified.Output);
Console.WriteLine("PASS callers of a native-backed and a managed assumption verify and their reports name it");

var gates = Path.Combine(root, "gates.json");
File.WriteAllText(gates, JsonSerializer.Serialize(new
{
    schema = 1, proofRoot = "Consumer", outputRoot = "GateOutputs",
    gates = new[] { new
    {
        name = "assumed", assembly = Path.GetRelativePath(root, appDll),
        method = "AssumedFixture.Application::Entry(ulong)", profiles = new[] { "scalar" },
        proof = "CallerProof.lean", theorem = "ExampleProof.correctness",
        imports = new[] { Path.GetFileName(sidecar) },
        importImplementations = new Dictionary<string, string>
        {
            ["AssumedFixture.Lib"] = Path.GetRelativePath(root, dll)
        },
        importSha256 = new Dictionary<string, string> { ["AssumedFixture.Lib"] = Sha(dll) },
        importInterfaceSha256 = new Dictionary<string, string> { ["AssumedFixture.Lib"] = interfaceDigest }
    } }
}));
var gateResults = Path.Combine(root, "GateResults", "results.json");
var gated = Execute([.. cli, "gates", gates, "--results", gateResults]);
var row = JsonDocument.Parse(File.ReadAllText(gateResults)).RootElement
    .GetProperty("rows").EnumerateArray().Single();
if (gated.Code != 0 || row.GetProperty("status").GetString() != "verified-assuming" ||
    !gated.Output.Contains("ASSUMING assumed/scalar/production", StringComparison.Ordinal) ||
    !gated.Output.Contains("1 verified assuming unproved contracts", StringComparison.Ordinal))
    throw new InvalidOperationException("The gate did not mark the assumed import's caller: " + gated.Output);
RequireAssumedReport(row.GetProperty("output").GetString()!, null);
var plan = Path.Combine(root, "plan.json");
var planned = Execute([.. cli, "gates", gates, "--plan", "1", "--format", "json"]);
if (planned.Code != 0) throw new InvalidOperationException("The gate plan failed: " + planned.Output);
File.WriteAllText(plan, planned.Stdout);
var resultsCheck = Execute([.. cli, "gates", gates, "--require-results", Path.GetDirectoryName(gateResults)!,
    "--plan", plan]);
if (resultsCheck.Code != 0)
    throw new InvalidOperationException("A verified-assuming row did not pass its results check: " +
        resultsCheck.Output);
Console.WriteLine("PASS a gate reports the caller as verified-assuming, which its results check accepts");

var full = Execute([.. cli, "verify", caller, "--proof", Path.Combine(consumer, "CallerProof.lean"),
    "--proof-root", consumer, "--force-full-verify"]);
if (full.Code != 1 || !full.Output.Contains("cannot check an assumed contract import", StringComparison.Ordinal) ||
    File.Exists(Path.Combine(caller, "verified.json")))
    throw new InvalidOperationException("Full verification accepted an assumed import: " + full.Output);
Console.WriteLine("PASS full verification refuses an assumed import");

// Mid proves its AddOne against Lib's assumed AddOne; its proved export must carry that assumption to Top.
var midDll = Path.Combine(middle, "bin/AssumedFixture.Mid.dll");
var topDll = Path.Combine(top, "bin/AssumedFixture.Top.dll");
var midArtifact = Path.Combine(root, "MidArtifact");
var midSidecar = Path.Combine(root, "AssumedFixture.Mid.leancil.contracts");
Run([.. cli, "extract", midDll, "AssumedFixture.Middle::AddOne(ulong)", midArtifact, .. Imports()]);
File.WriteAllText(Path.Combine(midArtifact, "verification.json"), JsonSerializer.Serialize(new
{
    schema = 1, proof = Path.GetRelativePath(midArtifact, Path.Combine(midPackage, "CallerProof.lean")),
    theorem = "ExampleProof.correctness", proofRoot = Path.GetRelativePath(midArtifact, midPackage)
}));
var midManifest = Path.Combine(root, "mid-export.json");
File.WriteAllText(midManifest, JsonSerializer.Serialize(new
{
    schema = 1, assembly = midDll, proofRoot = midPackage,
    @interface = new[] { new { module = "MidPublished", source = Path.Combine(midPackage, "MidPublished.lean") } },
    exports = new[] { new { method = "AssumedFixture.Middle::AddOne(ulong)", artifact = midArtifact,
        contract = "ImportFixture.addOne", theorem = "ExampleProof.correctness" } }
}));
var midExported = Execute([.. cli, "export-contracts", midManifest, "--output", midSidecar]);
if (midExported.Code != 0 ||
    !midExported.Output.Contains("Conditional on assumed imports:", StringComparison.Ordinal))
    throw new InvalidOperationException("The conditional export did not name its assumed import: " +
        midExported.Output);
var midContract = JsonNode.Parse(File.ReadAllText(midSidecar))!.AsObject();
var inherited = midContract["exports"]![0]!["assumedDependencies"]!.AsArray().Single()!;
if (midContract["exports"]![0]!.AsObject().ContainsKey("assumption") ||
    midContract["certifications"]![0]!["theorem"] is null ||
    midContract["certifications"]![0]!.AsObject().ContainsKey("assumption") ||
    inherited["assemblyIdentity"]!.GetValue<string>() != libraryIdentity ||
    inherited["identity"]!.GetValue<string>() != addOne || inherited["assumption"]!.GetValue<string>() != Assumption)
    throw new InvalidOperationException("The proved export did not pin its assumed dependency: " + midContract);
var midDigest = midContract["interfaceDigest"]!.GetValue<string>();
var topArtifact = Path.Combine(root, "TopArtifact");
Run([.. cli, "extract", topDll, "AssumedFixture.Top::Entry(ulong)", topArtifact,
    .. Import(midSidecar, midDll, midDigest), .. Imports()]);
var topVerified = Execute([.. cli, "verify", topArtifact, "--proof", Path.Combine(consumer, "CallerProof.lean"),
    "--proof-root", consumer]);
if (topVerified.Code != 0)
    throw new InvalidOperationException("The transitive caller did not verify: " + topVerified.Output);
RequireAssumedReport(topArtifact, topVerified.Output, direct: false);
Console.WriteLine("PASS a transitive assumption reaches the proved export's pinned record and the final report");

// Dropping the inherited assumption from Mid's export, even under a digest the caller pins, rejects on import.
var laundered = JsonNode.Parse(File.ReadAllText(midSidecar))!.AsObject();
laundered["exports"]![0]!.AsObject().Remove("assumedDependencies");
BindContractInterface(laundered);
var launderedDigest = laundered["interfaceDigest"]!.GetValue<string>();
var launderedSidecar = Path.Combine(root, "Laundered", "AssumedFixture.Mid.leancil.contracts");
Directory.CreateDirectory(Path.GetDirectoryName(launderedSidecar)!);
File.WriteAllText(launderedSidecar, laundered.ToJsonString());
var launderedOutput = Path.Combine(root, "LaunderedArtifact");
var launderedRun = Execute([.. cli, "extract", topDll, "AssumedFixture.Top::Entry(ulong)", launderedOutput,
    .. Import(launderedSidecar, midDll, launderedDigest), .. Imports()]);
if (launderedRun.Code != 1 ||
    !launderedRun.Output.Contains("relies on assumed contracts its export does not name", StringComparison.Ordinal) ||
    File.Exists(Path.Combine(launderedOutput, "identity.json")))
    throw new InvalidOperationException("A proved export hid its assumed dependency: " + launderedRun.Output);
Console.WriteLine("PASS a proved export that omits its assumed dependency rejects on import");

void Reject(Action<JsonObject> mutate, string marker, Action<JsonObject>? export = null)
{
    var changed = JsonNode.Parse(original)!.AsObject();
    mutate(changed["certifications"]![0]!.AsObject());
    string? digest = null;
    if (export is not null)
    {
        export(changed["exports"]![0]!.AsObject());
        BindContractInterface(changed);
        digest = changed["interfaceDigest"]!.GetValue<string>();
    }
    File.WriteAllText(sidecar, changed.ToJsonString());
    try
    {
        var output = Path.Combine(root, "Rejected-" + Guid.NewGuid().ToString("N"));
        var rejected = Execute(Extract("Entry", output, digest));
        if (rejected.Code != 1 || !rejected.Output.Contains(marker, StringComparison.Ordinal) ||
            File.Exists(Path.Combine(output, "identity.json")))
            throw new InvalidOperationException("An invalid assumed certification was accepted: " + rejected.Output);
    }
    finally { File.WriteAllText(sidecar, original); }
}
if (certifications[0]!["identity"]!.GetValue<string>() != published["exports"]![0]!["identity"]!.GetValue<string>() ||
    !certifications[0]!["identity"]!.GetValue<string>().EndsWith("::AddOne(System.UInt64)", StringComparison.Ordinal))
    throw new InvalidOperationException("The first certification is not the entry's import: " + original);
Reject(record => record["staticIdentities"] = new JsonArray(new JsonObject
{
    ["identity"] = "1", ["assemblyIdentity"] = published["assemblyIdentity"]!.GetValue<string>(),
    ["fieldName"] = "System.UInt64 AssumedFixture.Accelerators::Table"
}), "cannot carry static identities");
Reject(record => record["theorem"] = "Forged.certification", "cannot also name a theorem");
void Prove(JsonObject record)
{
    record.Remove("assumption");
    record["theorem"] = "Forged.certification";
    record["statement"] = "Forged.statement";
    record["statementDigest"] = new string('d', 64);
}
// The pinned export says assumed, so a certification claiming a proof cannot replace the assumption.
Reject(Prove, "disagree on whether it is assumed");
// Proving the export under a digest the caller pins keeps the body validation, which stops at the P/Invoke.
Reject(Prove, "no managed IL body", export => export.Remove("assumption"));
// A certification cannot turn a pinned proved export into an assumed one.
Reject(_ => { }, "disagree on whether it is assumed", export => export.Remove("assumption"));
Console.WriteLine("PASS assumed statics, an assumption with a theorem, a certification that disagrees with its " +
    "pinned export and a proved native body reject on import");

// A span of a primitive crosses the boundary as one span value: an assumed export over spans publishes its typed
// signature, and a caller that passes spans binds the import slot, also where the export is generic over the
// span's element.
var spanSource = Path.Combine(producer, "SpanImportFixture.lean");
File.Copy(At("Tests/ContractImports/SpanImportFixture.lean"), spanSource);
var spanManifest = Path.Combine(root, "span-export.json");
const string byteSpans = "System.ReadOnlySpan`1<System.Byte>,System.Span`1<System.Byte>";
var spanSidecar = Path.Combine(root, "Spans", "AssumedFixture.Lib.leancil.contracts");
Directory.CreateDirectory(Path.GetDirectoryName(spanSidecar)!);
File.WriteAllText(spanManifest, JsonSerializer.Serialize(new
{
    schema = 1, assembly = dll, proofRoot = producer,
    @interface = new[] { new { module = "SpanImportFixture", source = spanSource } },
    exports = new object[]
    {
        new { method = $"AssumedFixture.Accelerators::Copy({byteSpans})",
            contract = "SpanImportFixture.copy", assumption = "Copy copies its source span to its target span.",
            profiles = new[] { new { profile = "scalar" } } },
        new { method = "AssumedFixture.Accelerators::CopyGeneric(System.ReadOnlySpan`1<T>,System.Span`1<T>)",
            typeArguments = new[] { "System.Byte" }, contract = "SpanImportFixture.copy",
            assumption = "CopyGeneric copies its source span to its target span.",
            profiles = new[] { new { profile = "scalar" } } }
    }
}));
var spanExported = Execute([.. cli, "export-contracts", spanManifest, "--output", spanSidecar]);
if (spanExported.Code != 0)
    throw new InvalidOperationException("An assumed export over spans was not published: " + spanExported.Output);
var spanContract = JsonNode.Parse(File.ReadAllText(spanSidecar))!.AsObject();
var spanExports = spanContract["exports"]!.AsArray();
bool SpanParameters(JsonNode export) => export["typedSignature"]!["parameters"]!.AsArray() is var parameters &&
    parameters.Count == 2 && parameters.All(parameter => parameter!["kind"]!.GetValue<string>() == "span");
if (spanExports.Count != 2 || !spanExports.All(export => SpanParameters(export!)))
    throw new InvalidOperationException("The span parameters were not recorded as spans: " + spanContract);
foreach (var entry in new[] { "CopyEntry", "CopyGenericEntry" })
{
    var spanCaller = Path.Combine(root, "SpanCallerArtifact-" + entry);
    Run([.. cli, "extract", appDll, $"AssumedFixture.Application::{entry}({byteSpans})", spanCaller,
        .. Import(spanSidecar, dll, spanContract["interfaceDigest"]!.GetValue<string>())]);
    Run([.. cli, "check", spanCaller]);
    var verifiedSpan = Execute([.. cli, "verify", spanCaller, "--proof",
        Path.Combine(consumer, "SpanCallerProof.lean"), "--proof-root", consumer,
        "--theorem", "SpanCallerProof.correctness"]);
    var assumption = entry[..^"Entry".Length] + " copies its source span to its target span.";
    if (verifiedSpan.Code != 0 ||
        !verifiedSpan.Output.Contains("Verified assuming unproved contracts", StringComparison.Ordinal) ||
        !verifiedSpan.Output.Contains(assumption, StringComparison.Ordinal))
        throw new InvalidOperationException($"{entry} did not verify with its assumed copy: {verifiedSpan.Output}");
}
Console.WriteLine("PASS assumed exports over spans, one generic over the element, publish span parameters and " +
    "their callers verify against the assumed copy");
