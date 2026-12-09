#!/usr/bin/env dotnet
#:property PublishAot=false
#:include ../scripts/Verification/Verification.cs
#:include ../scripts/Checking/DeepChecks.cs
#:include ../scripts/Checking/FailureReports.cs
#:include ../scripts/Checking/LeanDiagnostics.cs
#:include ../scripts/Checking/BindingImage.cs
#:include ../scripts/Checking/DeepCheckInputs.cs

using System.Text.Json;
using System.Text.Json.Nodes;

// A library method whose body reaches a P/Invoke exports its contract as a stated assumption; a caller in another
// assembly verifies conditionally on it, directly and through a gate, and its report names the assumption.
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
    public static ulong Managed(ulong value) => value + 1;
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
}
""");
Run(["dotnet", "build", Path.Combine(app, "App.csproj"), "-c", "Release"]);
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
var consumer = Package("Consumer", "CallerProof");
var contractSource = Path.Combine(producer, "PublishedAccelerators.lean");
File.Copy(At("Tests/ContractImports/ImportFixture.lean"), contractSource);
File.Copy(At("Tests/ContractImports/Caller.lean"), Path.Combine(consumer, "CallerProof.lean"));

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
Manifest(Assumed("AssumedFixture.Accelerators::Managed(ulong)"));
RejectExport("requires a method whose body reaches a P/Invoke");
Manifest(Assumed("AssumedFixture.Accelerators::AddOne(ulong)", artifact: "Artifact", theorem: "Proof.correctness"));
RejectExport("cannot also specify artifact, theorem");
Manifest(Assumed("AssumedFixture.Accelerators::AddOne(ulong)"));
RejectExport("A source bundle cannot carry assumed exports", "--bundle", Path.Combine(root, "Bundles"));
Console.WriteLine("PASS a managed method, an assumption with a proof artifact and a bundled assumption reject");

Manifest(Assumed("AssumedFixture.Accelerators::AddOne(ulong)"),
    Assumed("AssumedFixture.Accelerators::AddOneGenerated(ulong)"));
var exported = Execute([.. cli, "export-contracts", manifest, "--output", sidecar]);
if (exported.Code != 0 || !exported.Output.Contains("Assumed without proof:", StringComparison.Ordinal))
    throw new InvalidOperationException("Assumed exports were not published: " + exported.Output);
var original = File.ReadAllText(sidecar);
var published = JsonNode.Parse(original)!.AsObject();
var certifications = published["certifications"]!.AsArray();
if (certifications.Count != 2 || certifications.Any(record =>
        record!["assumption"]?.GetValue<string>() != Assumption || record.AsObject().ContainsKey("theorem") ||
        record.AsObject().ContainsKey("statement") || record["staticIdentities"]!.AsArray().Count != 0) ||
    published["exports"]!.AsArray().Any(export => export!["kind"]!.GetValue<string>() != "method" ||
        export.AsObject().ContainsKey("initializationAssumptions")))
    throw new InvalidOperationException("Assumed certifications were not recorded without a theorem: " + original);
Console.WriteLine("PASS DllImport and LibraryImport callers export assumed certifications with no theorem or statics");

var interfaceDigest = published["interfaceDigest"]!.GetValue<string>();
string[] Imports() => ["--import", sidecar, "--import-implementation", "AssumedFixture.Lib=" + dll,
    "--import-sha256", "AssumedFixture.Lib=" + Sha(dll), "--import-interface-sha256",
    "AssumedFixture.Lib=" + interfaceDigest];
string[] Extract(string method, string output) =>
    [.. cli, "extract", appDll, "AssumedFixture.Application::" + method + "(ulong)", output, .. Imports()];
var caller = Path.Combine(root, "CallerArtifact");
Run(Extract("Entry", caller));
Run(Extract("Generated", Path.Combine(root, "GeneratedArtifact")));
var verified = Execute([.. cli, "verify", caller, "--proof", Path.Combine(consumer, "CallerProof.lean"),
    "--proof-root", consumer]);
void RequireAssumedReport(string output, string? text)
{
    var import = JsonDocument.Parse(File.ReadAllText(Path.Combine(output, "verified.json"))).RootElement
        .GetProperty("imports").EnumerateArray().Single();
    if (import.GetProperty("acceptedVia").GetString() != "assumption" ||
        import.GetProperty("assumption").GetString() != Assumption ||
        import.TryGetProperty("certificationTheorem", out var theorem) && theorem.ValueKind != JsonValueKind.Null ||
        !import.GetProperty("deploymentObligation").GetString()!.Contains("No proof covers",
            StringComparison.Ordinal) ||
        text is not null && (!text.Contains("Imported contract accepted via assumption", StringComparison.Ordinal) ||
            !text.Contains("Stated assumption", StringComparison.Ordinal) ||
            !text.Contains(Assumption, StringComparison.Ordinal)))
        throw new InvalidOperationException("The report did not name the assumed import: " + import + "\n" + text);
}
if (verified.Code != 0)
    throw new InvalidOperationException("The conditional caller did not verify: " + verified.Output);
RequireAssumedReport(caller, verified.Output);
Console.WriteLine("PASS a caller verifies conditionally on the assumed contract and its report names the assumption");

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
var gated = Execute([.. cli, "gates", gates, "--results", Path.Combine(root, "gate-results.json")]);
var row = JsonDocument.Parse(File.ReadAllText(Path.Combine(root, "gate-results.json"))).RootElement
    .GetProperty("rows").EnumerateArray().Single();
if (gated.Code != 0 || row.GetProperty("status").GetString() != "verified")
    throw new InvalidOperationException("The gate did not verify the assumed import's caller: " + gated.Output);
RequireAssumedReport(row.GetProperty("output").GetString()!, null);
Console.WriteLine("PASS a gate verifies the caller conditionally on the assumed contract");

var full = Execute([.. cli, "verify", caller, "--proof", Path.Combine(consumer, "CallerProof.lean"),
    "--proof-root", consumer, "--force-full-verify"]);
if (full.Code != 1 || !full.Output.Contains("cannot check an assumed contract import", StringComparison.Ordinal) ||
    File.Exists(Path.Combine(caller, "verified.json")))
    throw new InvalidOperationException("Full verification accepted an assumed import: " + full.Output);
Console.WriteLine("PASS full verification refuses an assumed import");

void Reject(Action<JsonObject> mutate, string marker)
{
    var changed = JsonNode.Parse(original)!.AsObject();
    mutate(changed["certifications"]![0]!.AsObject());
    File.WriteAllText(sidecar, changed.ToJsonString());
    try
    {
        var output = Path.Combine(root, "Rejected-" + Guid.NewGuid().ToString("N"));
        var rejected = Execute(Extract("Entry", output));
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
// A proved certification keeps its body validation, which stops at the P/Invoke.
Reject(record =>
{
    record.Remove("assumption");
    record["theorem"] = "Forged.certification";
    record["statement"] = "Forged.statement";
    record["statementDigest"] = new string('d', 64);
}, "no managed IL body");
Console.WriteLine("PASS assumed statics, an assumption with a theorem and a proved native body reject on import");
