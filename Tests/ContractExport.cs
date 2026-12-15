#!/usr/bin/env dotnet
#:property PublishAot=false
#:package Mono.Cecil
#:include ../scripts/Verification/Verification.cs
#:include ../scripts/Checking/DeepChecks.cs
#:include ../scripts/Checking/FailureReports.cs
#:include ../scripts/Checking/BindingImage.cs
#:include ../scripts/Checking/DeepCheckInputs.cs
#:include ../scripts/Consumer/ConsumerVerification.cs
#:include ../scripts/Checking/LeanDiagnostics.cs
#:include ../scripts/CI/ExportVerificationSuites.cs

using System.Text.Json;
using System.Text.Json.Nodes;
using Mono.Cecil;

string? cohort = ExportVerificationSuites.Select(args);
if (cohort is null)
{
    foreach (ExportSuite entry in ExportVerificationSuites.Plan())
        Run(["dotnet", "run", "--file", entry.Script, "--", .. entry.Arguments],
            streamOutput: true, progress: "Export cohort " + entry.Cohort);
    return;
}
ExportCaseLedger completed = new(cohort);
string[] cli = ["dotnet", ExtractorPath];
string root = At("artifacts/ContractExport-" + Guid.NewGuid().ToString("N"));
string libraryRoot = Path.Combine(root, "Lib");
string appRoot = Path.Combine(root, "App");
string package = Path.Combine(root, "Package");
string callerPackage = Path.Combine(root, "CallerPackage");
string artifact = Path.Combine(root, "ExportArtifact");
string secondArtifact = Path.Combine(root, "SecondExportArtifact");
string callerArtifact = Path.Combine(root, "CallerArtifact");
string bundle = Path.Combine(root, "Bundles");
string manifestPath = Path.Combine(root, "export.json");
Directory.CreateDirectory(libraryRoot);
Directory.CreateDirectory(appRoot);
Directory.CreateDirectory(package);
Directory.CreateDirectory(callerPackage);
File.WriteAllText(Path.Combine(libraryRoot, "Lib.csproj"), """
<Project Sdk="Microsoft.NET.Sdk"><PropertyGroup><TargetFramework>net11.0</TargetFramework>
<AssemblyName>ImportFixture.Lib</AssemblyName><Optimize>true</Optimize></PropertyGroup></Project>
""");
File.WriteAllText(Path.Combine(appRoot, "App.csproj"), """
<Project Sdk="Microsoft.NET.Sdk"><PropertyGroup><TargetFramework>net11.0</TargetFramework>
<AssemblyName>ImportFixture.App</AssemblyName><Optimize>true</Optimize></PropertyGroup>
<ItemGroup><ProjectReference Include="../Lib/Lib.csproj" /></ItemGroup></Project>
""");
string librarySource = Path.Combine(libraryRoot, "Library.cs");
File.WriteAllText(librarySource, "namespace ImportFixture; public static class Library { public static ulong AddOne(ulong value) => value + 1; public static ulong AddSame(ulong value) => value + 1; " +
    "public static ulong Generic<T>(ulong value) => value + 1; internal static ulong Hidden(ulong value) => value + 1; } " +
    "public struct Value { public ulong Field; public ulong Add(ulong value) => value + Field; " +
    "public ulong Init { readonly get => Field; init => Field = value; } } " +
    "public static class Seeded { public static readonly ulong Seed = (ulong)System.Environment.ProcessorCount; } " +
    "public struct ConstantWord { public ulong Value; public ConstantWord(ulong value) { Value = value; } " +
    "public static implicit operator ConstantWord(ulong value) => new(value); public static readonly ConstantWord One = 1ul; } " +
    "public static class StaticReader { public static ulong Read() { ConstantWord copy = ConstantWord.One; copy.Value += 1; return copy.Value; } }\n");
File.WriteAllText(Path.Combine(appRoot, "Application.cs"), "namespace ImportFixture; public static class Application { public static ulong Entry(ulong value) => Library.AddOne(value); }\n");
if (cohort == "protected")
{
    File.WriteAllText(librarySource, """
        namespace ImportFixture;
        public class Library
        {
            protected static ulong AddOne(ulong value) => value + 1;
        }
        """);
    File.WriteAllText(Path.Combine(appRoot, "Application.cs"), """
        namespace ImportFixture;
        public class Application : Library
        {
            public static ulong Entry(ulong value) => AddOne(value);
        }
        """);
}
Run(["dotnet", "build", Path.Combine(appRoot, "App.csproj"), "-c", "Release"]);
string library = Path.Combine(libraryRoot, "bin", "ImportFixture.Lib.dll");
string app = Path.Combine(appRoot, "bin", "ImportFixture.App.dll");
string sidecar = Path.Combine(libraryRoot, "bin", "ImportFixture.Lib.leancil.contracts");
string revision = Run(["git", "rev-parse", "HEAD"], Root).Trim();
File.WriteAllText(Path.Combine(package, "lakefile.toml"),
    "name = \"producer\"\n[[require]]\nname = \"leancil\"\ngit = " + JsonSerializer.Serialize(Root.Replace('\\', '/')) +
    "\nrev = \"" + revision + "\"\n[[lean_lib]]\nname = \"PublishedArithmetic\"\n[[lean_lib]]\nname = \"LibProof\"\n");
File.Copy(At("lean-toolchain"), Path.Combine(package, "lean-toolchain"));
string contractSource = Path.Combine(package, "PublishedArithmetic.lean");
File.Copy(At("Tests/ContractImports/ImportFixture.lean"), contractSource);
string proof = Path.Combine(package, "LibProof.lean");
File.WriteAllText(proof, """
import Extracted
import PublishedArithmetic
import CIL.Safety.SymbolicExecution

namespace LibProof
open CIL.Safety
theorem correctness : CIL.Safety.MethodContract.Holds ImportFixture.addOne Extracted.program 0 := by
  rintro value memory formed
  dsimp only [ImportFixture.addOne, MethodContract.Returns]
  have subtractMax : value - 18446744073709551615#64 = value + 1 := by
    rw [BitVec.sub_eq_add_neg]
    rfl
  refine MethodContract.Holds.intro (c := ImportFixture.addOne) (input := value)
    memory (value + 1) ?execution (Confined.refl _ memory) ?post
  case post => simp only [ImportFixture.addOne, CIL.importedPost]
  case execution =>
    cil_checked_steps [subtractMax]
    all_goals bv_omega
theorem unrelated : True := True.intro
def proofDefinition : CIL.Safety.MethodContract.Holds ImportFixture.addOne Extracted.program 0 := correctness
end LibProof
""");
Run(["lake", "update"], package);
File.WriteAllText(Path.Combine(callerPackage, "lakefile.toml"),
    "name = \"consumer\"\n[[require]]\nname = \"leancil\"\ngit = " + JsonSerializer.Serialize(Root.Replace('\\', '/')) +
    "\nrev = \"" + revision + "\"\n[[lean_lib]]\nname = \"Caller\"\n");
File.Copy(At("lean-toolchain"), Path.Combine(callerPackage, "lean-toolchain"));
string callerProof = Path.Combine(callerPackage, "Caller.lean");
File.Copy(At("Tests/ContractImports/Caller.lean"), callerProof);
Run(["lake", "update"], callerPackage);

void ExtractLibrary()
{
    Run([.. cli, "extract", library, "ImportFixture.Library::AddOne(ulong)", artifact]);
    File.WriteAllText(Path.Combine(artifact, "verification.json"), JsonSerializer.Serialize(new
    {
        schema = 1, proof = Path.GetRelativePath(artifact, proof).Replace('\\', '/'), theorem = "LibProof.correctness",
        proofRoot = Path.GetRelativePath(artifact, package).Replace('\\', '/')
    }));
}

JsonObject ProducerManifest(string theorem = "LibProof.correctness") => JsonSerializer.SerializeToNode(new
{
    schema = 1, assembly = library, proofRoot = package,
    @interface = new[] { new { module = "PublishedArithmetic", source = contractSource } },
    exports = new[] { new { method = "ImportFixture.Library::AddOne(ulong)", artifact, contract = "ImportFixture.addOne", theorem } }
})!.AsObject();

void Export(JsonObject manifest)
{
    File.WriteAllText(manifestPath, manifest.ToJsonString());
    Run([.. cli, "export-contracts", manifestPath, "--output", sidecar, "--bundle", bundle]);
}

void RejectExport(JsonObject manifest, string marker, string? previous)
{
    File.WriteAllText(manifestPath, manifest.ToJsonString());
    (int Code, string Output, string Stdout, string Stderr) result = Execute([.. cli, "export-contracts", manifestPath, "--output", sidecar]);
    if (result.Code != 1 || !result.Output.Contains(marker, StringComparison.Ordinal) ||
        (previous is null ? File.Exists(sidecar) : !File.Exists(sidecar) || Sha(sidecar) != previous))
        throw new InvalidOperationException("Failed export changed/published a sidecar: " + result.Output);
}

ExtractLibrary();
if (cohort == "core")
{
    RejectExport(ProducerManifest("LibProof.unrelated"), "Type mismatch", null);
    completed.CompleteCase("core.unrelated");
    RejectExport(ProducerManifest("LibProof.proofDefinition"), "Expected a theorem", null);
    completed.CompleteCase("core.definition");
    string honestProof = File.ReadAllText(proof);
    File.AppendAllText(proof, """

    macro_rules
      | `(theorem $name:ident : _root_.CIL.Safety.MethodContract.Holds $_contract:term $_program:term $_index:term := $_proof:term) =>
          `(theorem $name:ident : True := True.intro)
    """);
    RejectExport(ProducerManifest(), "Theorem statement mismatch: LeanCILExportAudit.certified", null);
    File.WriteAllText(proof, honestProof);
    completed.CompleteCase("core.wrapper-true");
}
Export(ProducerManifest());
JsonObject first = JsonNode.Parse(File.ReadAllText(sidecar))!.AsObject();
string interfaceDigest = first["interfaceDigest"]!.GetValue<string>();
string closureDigest = first["exports"]![0]!["closureDigest"]!.GetValue<string>();
string implementation = Sha(library);
string firstSidecar = Sha(sidecar);
if (first["implementationSha256"]!.GetValue<string>() != implementation || first["certifications"]!.AsArray().Count != 1 ||
    first["exports"]![0]!["kind"]!.GetValue<string>() != "method" ||
    first["certifications"]![0]!["theorem"]!.GetValue<string>() != "LeanCILExportAudit.certified" ||
    string.IsNullOrWhiteSpace(first["certifications"]![0]!["statement"]!.GetValue<string>()) ||
    !System.Text.RegularExpressions.Regex.IsMatch(first["certifications"]![0]!["statementDigest"]!.GetValue<string>(), @"\A[0-9a-f]{64}\z"))
    throw new InvalidOperationException("Export did not bind the actual implementation and complete certification.");
string locator = first["fullVerificationLocator"]!.GetValue<string>();
if (Path.IsPathRooted(locator) || locator.Contains('\\')) throw new InvalidOperationException("Bundle locator is not portable.");
string publishedBundle = Path.GetFullPath(locator, Path.GetDirectoryName(sidecar)!);
JsonObject inventory = JsonNode.Parse(File.ReadAllText(Path.Combine(publishedBundle, "bundle.json")))!.AsObject();
foreach (string path in Directory.EnumerateFiles(publishedBundle, "*", SearchOption.AllDirectories))
    if (Path.GetFileName(path).Contains(".olean", StringComparison.Ordinal) || Path.GetExtension(path) is ".dll" or ".ilean" or ".c" or ".o")
        throw new InvalidOperationException("Source bundle contained compiled output: " + path);
if (inventory["files"]!.AsObject().Any(pair => pair.Key.StartsWith("consumer/.lake/packages/leancil/", StringComparison.Ordinal)) ||
    !inventory["files"]!.AsObject().Any(pair => pair.Key.StartsWith("framework/CIL/", StringComparison.Ordinal)) ||
    !inventory["files"]!.AsObject().ContainsKey("exports/0/ExportAudit.lean"))
    throw new InvalidOperationException("Source bundle duplicated the framework package or omitted its framework/audit source closure.");
// A verifier needs the compatibility key and the producing revision without a second source.
if (inventory["frameworkKey"]?.GetValue<string>() != first["frameworkKey"]!.GetValue<string>() ||
    inventory["leanCilRevision"]?.GetValue<string>() != revision)
    throw new InvalidOperationException("Source bundle did not record its framework key and LeanCIL revision: " + inventory.ToJsonString());

void ExtractCaller()
{
    Run([.. cli, "extract", app, "ImportFixture.Application::Entry(ulong)", callerArtifact, "--import", sidecar,
        "--import-implementation", "ImportFixture.Lib=" + library, "--import-sha256", "ImportFixture.Lib=" + Sha(library),
        "--import-interface-sha256", "ImportFixture.Lib=" + interfaceDigest]);
}

string CallerVerify()
{
    ExtractCaller();
    return Run([.. cli, "verify", callerArtifact, "--proof", callerProof, "--proof-root", callerPackage]);
}

if (cohort != "core")
{
    if (cohort == "protected")
    {
        using var producerModule = ModuleDefinition.ReadModule(library);
        using var callerModule = ModuleDefinition.ReadModule(app);
        var producerType = producerModule.Types.Single(type => type.FullName == "ImportFixture.Library");
        var producerMethod = producerType.Methods.Single(method => method.Name == "AddOne");
        var callerType = callerModule.Types.Single(type => type.FullName == "ImportFixture.Application");
        var callerMethod = callerType.Methods.Single(method => method.Name == "Entry");
        var calls = callerMethod.Body.Instructions.Where(instruction =>
            instruction.Operand is MethodReference).ToArray();
        if (!producerMethod.IsFamily || !producerMethod.IsStatic || producerMethod.IsVirtual ||
            first["exports"]![0]!["visibility"]!.GetValue<string>() != "protected" ||
            callerType.BaseType.FullName != producerType.FullName || calls.Length != 1 ||
            calls[0].OpCode.Code != Mono.Cecil.Cil.Code.Call ||
            calls[0].Operand is not MethodReference called || called.FullName != producerMethod.FullName ||
            called.DeclaringType.Scope.Name != producerModule.Assembly.Name.Name)
            throw new InvalidOperationException("Fixture did not publish a statically resolved protected call.");
        completed.CompleteCase("protected.publication");

        CallerVerify();
        var report = JsonNode.Parse(File.ReadAllText(Path.Combine(callerArtifact, "verified.json")))!;
        if (report["schema"]!.GetValue<int>() != CertificateSchema ||
            report["contractImports"]!.AsArray().Count != 1 ||
            report["imports"]![0]!["acceptedVia"]!.GetValue<string>() != "published-certification" ||
            !report["imports"]![0]!["deploymentObligation"]!.GetValue<string>()
                .Contains("exact implementation bytes", StringComparison.Ordinal))
            throw new InvalidOperationException("Derived caller lost its imported contract trust boundary.");
        completed.CompleteCase("protected.caller");

        // Rebind every metadata digest so rejection must check the actual DLL's visibility.
        var tampered = first.DeepClone().AsObject();
        tampered["exports"]![0]!["visibility"] = "public";
        var descriptor = new JsonObject();
        foreach (var field in new[] { "schema", "semanticsVersion", "formatVersion", "frameworkKey",
            "assemblyIdentity", "targetFramework", "interfaceModules", "exports", "dependencies" })
            descriptor[field] = tampered[field]!.DeepClone();
        var tamperedDigest = ContentKey(descriptor.ToJsonString());
        tampered["interfaceDigest"] = tamperedDigest;
        foreach (var certification in tampered["certifications"]!.AsArray())
            certification!["interfaceDigest"] = tamperedDigest;
        var rejectedArtifact = Path.Combine(root, "WrongVisibility");
        try
        {
            File.WriteAllText(sidecar, tampered.ToJsonString());
            var rejection = Execute([.. cli, "extract", app, "ImportFixture.Application::Entry(ulong)",
                rejectedArtifact, "--import", sidecar, "--import-implementation", "ImportFixture.Lib=" + library,
                "--import-sha256", "ImportFixture.Lib=" + implementation,
                "--import-interface-sha256", "ImportFixture.Lib=" + tamperedDigest]);
            if (rejection.Code != 1 || !rejection.Output.Contains("matching visibility", StringComparison.Ordinal) ||
                File.Exists(Path.Combine(rejectedArtifact, "identity.json")) ||
                File.Exists(Path.Combine(rejectedArtifact, "verified.json")))
                throw new InvalidOperationException(
                    "Protected visibility mismatch was not rejected: " + rejection.Output);
        }
        finally
        {
            File.WriteAllText(sidecar, first.ToJsonString());
        }
        completed.CompleteCase("protected.visibility");
        completed.Finish();
        Console.WriteLine("PASS protected static export, separately compiled derived caller and visibility rejection");
    }
    else
        Run(["dotnet", "run", "--file", "Tests/FullImportVerification.cs", "--", app, library, sidecar, publishedBundle,
            callerPackage, callerProof, package, proof, "--cohort", cohort], streamOutput: true,
            progress: "Independent full imported-library cohort " + cohort);
    return;
}
completed.CompleteCase("core.publication");
CallerVerify();
JsonElement initialCaller = JsonSerializer.Deserialize<JsonElement>(File.ReadAllText(Path.Combine(callerArtifact, "verified.json")));
if (initialCaller.GetProperty("schema").GetInt32() != CertificateSchema)
    throw new InvalidOperationException("Imported contract verification did not produce the current trust report.");
completed.CompleteCase("core.caller");
Console.WriteLine("PASS verified Lib -> generated sidecar -> App, with a source-only complete bundle");

// Run post-callback audit and SDK contract discovery against the same producer export bootstrap.
RejectPostAuditMutations(library, artifact, package, proof, contractSource, sidecar, completed);
ExportSuite coreSuite = ExportVerificationSuites.Plan().Single(entry => entry.Cohort == "core");
string discoveryChild = coreSuite.ChildScript ?? throw new InvalidDataException("Missing discovery child script.");
Run(["dotnet", "run", "--file", discoveryChild, "--", .. ExportVerificationSuites.DiscoveryArguments(
    sidecar, callerProof, callerPackage, package, proof, contractSource)],
    streamOutput: true, progress: "Contract discovery through SDK assets and carriers");
completed.CompleteCase("discovery.fixture");

string restricted = Sha(sidecar);
string Restriction(string name, string assembly, string method, params string[] options)
{
    string folder = Path.Combine(root, "Restriction-" + name);
    Run([.. cli, "extract", assembly, method, folder, .. options]);
    File.WriteAllText(Path.Combine(folder, "verification.json"), JsonSerializer.Serialize(new
    {
        schema = 1, proof = Path.GetRelativePath(folder, proof).Replace('\\', '/'), theorem = "LibProof.correctness",
        proofRoot = Path.GetRelativePath(folder, package).Replace('\\', '/')
    }));
    return folder;
}
JsonObject RestrictedManifest(string assembly, string method, string folder)
{
    JsonObject manifest = ProducerManifest();
    manifest["assembly"] = assembly;
    manifest["exports"]![0]!["method"] = method;
    manifest["exports"]![0]!["artifact"] = folder;
    return manifest;
}
const string shape = "Contract exports require a public or protected static, non-virtual, closed method.";
const string assumptions = "Contract export rejects static-value assumptions: ";
// An `init` accessor returns `void modreq(IsExternalInit)`; it is rejected as an instance method,
// before its signature reaches the typed-layout boundary.
foreach ((string Name, string[] Methods) restriction in new[]
{
    ("internal", new[] { "ImportFixture.Library::Hidden(ulong)" }),
    ("instance", new[] { "ImportFixture.Value::Add(ulong)", "ImportFixture.Value::set_Init(ulong)" })
})
{
    foreach ((string method, int index) in restriction.Methods.Select((method, index) => (method, index)))
        RejectExport(RestrictedManifest(library, method, Restriction(restriction.Name + (index == 0 ? "" : "-" + index),
            library, method)), shape, restricted);
    completed.CompleteCase("core." + restriction.Name);
}
string genericOutput = Path.Combine(root, "Restriction-generic");
(int Code, string Output, string Stdout, string Stderr) generic = Execute([.. cli, "extract", library,
    "ImportFixture.Library::Generic(ulong)", genericOutput]);
if (generic.Code != 1 || !generic.Output.Contains(
    "Contract method requires an exact closed generic instantiation.", StringComparison.Ordinal) ||
    File.Exists(Path.Combine(genericOutput, "Extracted.lean")) || File.Exists(Path.Combine(genericOutput, "identity.json")) ||
    File.Exists(Path.Combine(genericOutput, "verified.json")) || Sha(sidecar) != restricted)
    throw new InvalidOperationException("An open generic export candidate was not rejected before extraction: " + generic.Output);
completed.CompleteCase("core.generic");
string virtualAssembly = Path.Combine(root, "Virtual.dll");
using (ModuleDefinition module = ModuleDefinition.ReadModule(new MemoryStream(File.ReadAllBytes(library))))
{
    MethodDefinition method = module.GetType("ImportFixture.Library").Methods.Single(candidate => candidate.Name == "AddOne");
    method.IsVirtual = true;
    module.Write(virtualAssembly);
}
string virtualArtifact = Restriction("virtual", virtualAssembly, "ImportFixture.Library::AddOne(ulong)");
RejectExport(RestrictedManifest(virtualAssembly, "ImportFixture.Library::AddOne(ulong)", virtualArtifact), shape, restricted);
if (File.Exists(Path.Combine(virtualArtifact, "verified.json")))
    throw new InvalidOperationException("A rejected virtual export published a verification report.");
completed.CompleteCase("core.virtual");
string staticValueArtifact = Restriction("static-values", library, "ImportFixture.StaticReader::Read()",
    "--assume-initialized", "ImportFixture.ConstantWord");
JsonElement staticValueIdentity = JsonSerializer.Deserialize<JsonElement>(File.ReadAllText(Path.Combine(staticValueArtifact, "identity.json")));
if (staticValueIdentity.GetProperty("staticValues").GetArrayLength() != 1 ||
    staticValueIdentity.GetProperty("initializedTypes").GetArrayLength() != 1)
    throw new InvalidOperationException("Precondition: the real static-value export candidate must record its value and initialization assumption.");
RejectExport(RestrictedManifest(library, "ImportFixture.StaticReader::Read()", staticValueArtifact),
    assumptions + "staticValues", restricted);
if (File.Exists(Path.Combine(staticValueArtifact, "verified.json")))
    throw new InvalidOperationException("A rejected static-value export published a verification report.");
completed.CompleteCase("core.static-values");
Console.WriteLine("PASS generic, virtual and static-value export candidates reject without changing the published sidecar");
var initializedArtifact = Restriction("initialized", library, "ImportFixture.Library::AddOne(ulong)",
    "--assume-initialized", "ImportFixture.Seeded");
var initializedIdentityPath = Path.Combine(initializedArtifact, "identity.json");
var initializedIdentity = JsonNode.Parse(File.ReadAllText(initializedIdentityPath))!.AsObject();
initializedIdentity["initializationAssumptions"] = new JsonArray();
File.WriteAllText(initializedIdentityPath, initializedIdentity.ToJsonString());
RejectExport(RestrictedManifest(library, "ImportFixture.Library::AddOne(ulong)", initializedArtifact),
    "differs from regenerated assembly, extractor or configuration metadata", restricted);
completed.CompleteCase("core.initialized");
// Conditional exports are supported, but their producer sources must not shadow a published dependency.
RejectExport(RestrictedManifest(app, "ImportFixture.Application::Entry(ulong)",
    Restriction("imports", app, "ImportFixture.Application::Entry(ulong)", "--import", sidecar, "--import-implementation", "ImportFixture.Lib=" + library,
        "--import-sha256", "ImportFixture.Lib=" + Sha(library), "--import-interface-sha256", "ImportFixture.Lib=" + interfaceDigest)),
    "Contract interface module shadows a consumer source: PublishedArithmetic", restricted);
completed.CompleteCase("core.imports");
string customProfile = Path.Combine(root, "custom-profile.json");
// A realizable x64 group still cannot masquerade as the built-in scalar profile.
JsonObject profile = JsonNode.Parse(JsonSerializer.Serialize(new
{
    name = "scalar", architecture = "x64", nativeWidth = 64, littleEndian = true, advSimd = false, sse2 = true,
    ssse3 = true, sse42 = true, avx = false, avx2 = false, avx512F = false, avx512FVL = false, bmi1 = false,
    sse41 = true, avx512DQ = false, avx512DQVL = false, bmi2 = false, armBase64 = false, vector256Accelerated = false,
    x86Base64 = true, vector128Accelerated = true, avx512Vbmi = false, aes = false, armAes = false,
    vector512Accelerated = false
}))!.AsObject();
File.WriteAllText(customProfile, profile.ToJsonString());
RejectExport(RestrictedManifest(library, "ImportFixture.Library::AddOne(ulong)",
    Restriction("profile", library, "ImportFixture.Library::AddOne(ulong)", "@" + customProfile)),
    "Contract exports require an exact built-in profile.", restricted);
completed.CompleteCase("core.profile");
string referenceAssembly = Directory.EnumerateFiles(libraryRoot, "ImportFixture.Lib.dll", SearchOption.AllDirectories)
    .Single(path => path.Replace('\\', '/').Contains("/ref/", StringComparison.Ordinal));
RejectExport(RestrictedManifest(referenceAssembly, "ImportFixture.Library::AddOne(ulong)", artifact),
    "Cannot certify exports from a reference assembly.", restricted);
completed.CompleteCase("core.reference");
File.WriteAllText(manifestPath, ProducerManifest().ToJsonString());
(int Code, string Output, string Stdout, string Stderr) overlapping = Execute([.. cli, "export-contracts", manifestPath, "--output", sidecar,
    "--bundle", Path.Combine(package, "Bundles")]);
if (overlapping.Code == 0 || !overlapping.Output.Contains("Contract bundle output must be outside proof sources and extraction artifacts.", StringComparison.Ordinal) ||
    Sha(sidecar) != restricted || Directory.Exists(Path.Combine(package, "Bundles")))
    throw new InvalidOperationException("A bundle inside the proof sources was not rejected before publication: " + overlapping.Output);
completed.CompleteCase("core.bundle-location");
Console.WriteLine("PASS version 1 export restrictions reject each unsupported method shape, assumption, profile, reference assembly and bundle location");

string pinnedSidecar = Sha(sidecar);
string[] bundlesBefore = Directory.EnumerateDirectories(bundle).Order(StringComparer.Ordinal).ToArray();
// The extractor verifies against the framework copy beside it.
string frameworkManifest = Path.Combine(Path.GetDirectoryName(ExtractorPath)!, "verification", "lake-manifest.json");
byte[] frameworkManifestBytes = File.ReadAllBytes(frameworkManifest);
string authorProof = File.ReadAllText(proof);
try
{
    // The proof elaborates after the input snapshot and edits a bundled framework source; neither a bundle nor a sidecar may appear.
    File.WriteAllText(proof, authorProof.Replace("namespace LibProof", "run_cmd Lean.Elab.Command.liftIO <| IO.FS.withFile " +
        JsonSerializer.Serialize(frameworkManifest) + " .append (fun handle => handle.putStr \"\\n\")\nnamespace LibProof", StringComparison.Ordinal));
    File.WriteAllText(manifestPath, ProducerManifest().ToJsonString());
    (int Code, string Output, string Stdout, string Stderr) changed = Execute([.. cli, "export-contracts", manifestPath, "--output", sidecar, "--bundle", bundle]);
    if (File.ReadAllBytes(frameworkManifest).SequenceEqual(frameworkManifestBytes))
        throw new InvalidOperationException("Precondition: the export proof did not edit the framework source: " + changed.Output);
    if (changed.Code == 0 || !changed.Output.Contains("inputs changed during", StringComparison.OrdinalIgnoreCase) || Sha(sidecar) != pinnedSidecar ||
        !Directory.EnumerateDirectories(bundle).Order(StringComparer.Ordinal).SequenceEqual(bundlesBefore))
        throw new InvalidOperationException("A framework source changed during export was published: " + changed.Output);
}
finally
{
    File.WriteAllBytes(frameworkManifest, frameworkManifestBytes);
    File.WriteAllText(proof, authorProof);
}
Console.WriteLine("PASS a bundled framework source changed during export publishes neither a bundle nor a sidecar");
completed.CompleteCase("core.framework-change");

string commentedCopy = Path.Combine(root, "CommentedArithmetic.lean");
File.WriteAllText(commentedCopy, File.ReadAllText(contractSource) + "\n-- Same closure, different published text.\n");
JsonObject commentedPublication = ProducerManifest();
commentedPublication["interface"]![0]!["source"] = commentedCopy;
RejectExport(commentedPublication, "byte-identical to its proofRoot module: PublishedArithmetic", pinnedSidecar);
Console.WriteLine("PASS a published interface must be the proofRoot module the export proof compiled against");

// A CRLF checkout of the interface, which Lean reads as LF, publishes the same text and interface digest.
byte[] checkedOutContract = File.ReadAllBytes(contractSource);
byte[] pinnedSidecarBytes = File.ReadAllBytes(sidecar);
string lfContract = File.ReadAllText(contractSource).Replace("\r\n", "\n", StringComparison.Ordinal);
try
{
    File.WriteAllText(contractSource, lfContract.Replace("\n", "\r\n", StringComparison.Ordinal));
    Export(ProducerManifest());
    JsonObject crlf = JsonNode.Parse(File.ReadAllText(sidecar))!.AsObject();
    if (crlf["interfaceDigest"]!.GetValue<string>() != interfaceDigest ||
        crlf["interfaceModules"]![0]!["source"]!.GetValue<string>() != lfContract)
        throw new InvalidOperationException("A CRLF checkout changed the published contract interface.");
}
finally
{
    File.WriteAllBytes(contractSource, checkedOutContract);
    File.WriteAllBytes(sidecar, pinnedSidecarBytes);
}
completed.CompleteCase("core.interface-text");
Console.WriteLine("PASS a CRLF checkout of an interface publishes its LF text and the same interface digest");

JsonObject two = ProducerManifest();
JsonObject invalid = two["exports"]![0]!.DeepClone().AsObject();
invalid["theorem"] = "LibProof.unrelated";
two["exports"]!.AsArray().Add(invalid);
RejectExport(two, "Duplicate contract export method/profile pair", firstSidecar);
completed.CompleteCase("core.duplicate");

Run([.. cli, "extract", library, "ImportFixture.Library::AddSame(ulong)", secondArtifact]);
File.WriteAllText(Path.Combine(secondArtifact, "verification.json"), JsonSerializer.Serialize(new
{
    schema = 1, proof = Path.GetRelativePath(secondArtifact, proof).Replace('\\', '/'), theorem = "LibProof.correctness",
    proofRoot = Path.GetRelativePath(secondArtifact, package).Replace('\\', '/')
}));
invalid["method"] = "ImportFixture.Library::AddSame(ulong)";
invalid["artifact"] = secondArtifact;
RejectExport(two, "Type mismatch", firstSidecar);
completed.CompleteCase("core.partial-publication");
Console.WriteLine("PASS a later invalid export cannot publish a partial sidecar");

File.WriteAllText(librarySource, "namespace ImportFixture; public static class Library { public static ulong AddOne(ulong value) => unchecked(value - ulong.MaxValue); public static ulong AddSame(ulong value) => value + 1; }\n");
Run(["dotnet", "build", Path.Combine(libraryRoot, "Lib.csproj"), "-c", "Release"]);
if (Sha(library) == implementation) throw new InvalidOperationException("Precondition: the second library implementation must differ.");
ExtractLibrary();
Export(ProducerManifest());
JsonObject second = JsonNode.Parse(File.ReadAllText(sidecar))!.AsObject();
if (second["interfaceDigest"]!.GetValue<string>() != interfaceDigest || second["exports"]![0]!["closureDigest"]!.GetValue<string>() != closureDigest ||
    second["implementationSha256"]!.GetValue<string>() == implementation)
    throw new InvalidOperationException("A body-only rebuild changed the public contract identity or retained the old DLL hash.");
CallerVerify();
JsonElement reused = JsonSerializer.Deserialize<JsonElement>(File.ReadAllText(Path.Combine(callerArtifact, "verified.json")));
if (reused.GetProperty("libraryBuild").GetString() != "consumer-proof-cache")
    throw new InvalidOperationException("An unchanged consumer proof did not reuse its interface-bound proof result.");
if (!File.ReadAllText(Path.Combine(callerArtifact, "verified.json")).Contains(Sha(library), StringComparison.Ordinal))
    throw new InvalidOperationException("Reused caller report did not bind the new implementation hash.");
Console.WriteLine("PASS a new library body retains interface/closure identities, unchanged caller proof, cache reuse and new deployment hash");
completed.CompleteCase("core.body-rebuild");

string prior = Sha(sidecar);
string publishedOnly = Path.Combine(root, "PublishedOnly.lean");
string originalContractSource = File.ReadAllText(contractSource);
File.WriteAllText(publishedOnly, originalContractSource.Replace("output = input + 1", "output = input + 2", StringComparison.Ordinal));
if (File.ReadAllText(publishedOnly) == originalContractSource)
    throw new InvalidOperationException("Precondition: the independent published contract must differ from the producer contract.");
JsonObject differentPublication = ProducerManifest();
differentPublication["interface"]![0]!["source"] = publishedOnly;
RejectExport(differentPublication, "byte-identical to its proofRoot module: PublishedArithmetic", prior);
if (File.ReadAllText(contractSource) != originalContractSource)
    throw new InvalidOperationException("The independent closure mismatch fixture changed the producer proof interface.");
Console.WriteLine("PASS different valid published and proof contract closures cannot replace a published sidecar");
completed.CompleteCase("core.published-closure");
File.WriteAllText(contractSource, File.ReadAllText(contractSource).Replace("output = input + 1", "output = input + 2", StringComparison.Ordinal));
RejectExport(ProducerManifest(), "unsolved goals", prior);
Console.WriteLine("PASS a failing library contract cannot replace a published sidecar");
completed.CompleteCase("core.incorrect-post");

// Verify the caller's fixed postcondition under the original interface and warm its proof cache.
File.WriteAllText(contractSource, originalContractSource);
string callerSource = File.ReadAllText(callerProof);
File.AppendAllText(callerProof, """

    namespace IncrementClient
    open CIL.Safety
    def exactIncrement : MethodContract CIL.W64 CIL.W64 :=
      { ImportFixture.addOne with post := fun input _ _ output => output = input + 1 }
    theorem correctness : HoldsGiven Extracted.program Extracted.ImportsHold
        (fun linked => exactIncrement.Holds linked 0) := ExampleProof.correctness
    end IncrementClient
    """);
string[] fixedCaller = [.. cli, "verify", callerArtifact, "--proof", callerProof, "--proof-root", callerPackage,
    "--theorem", "IncrementClient.correctness"];
ExtractCaller();
Run(fixedCaller);
Run(fixedCaller);
string callerReport = Path.Combine(callerArtifact, "verified.json");
if (JsonSerializer.Deserialize<JsonElement>(File.ReadAllText(callerReport))
        .GetProperty("libraryBuild").GetString() != "consumer-proof-cache")
    throw new InvalidOperationException("The fixed-postcondition caller did not warm its proof cache.");

string unchangedImplementation = Sha(library);
File.WriteAllText(contractSource, originalContractSource.Replace("output = input + 1",
    "output = input + 1 ∨ output = input + 2", StringComparison.Ordinal));
File.WriteAllText(proof, File.ReadAllText(proof).Replace("case post => simp only [ImportFixture.addOne, CIL.importedPost]",
    "case post => exact Or.inl rfl", StringComparison.Ordinal));
Export(ProducerManifest());
JsonObject revised = JsonNode.Parse(File.ReadAllText(sidecar))!.AsObject();
var revisedInterface = revised["interfaceDigest"]!.GetValue<string>();
if (revisedInterface == interfaceDigest || revised["exports"]![0]!["closureDigest"]!.GetValue<string>() == closureDigest ||
    revised["implementationSha256"]!.GetValue<string>() != unchangedImplementation)
    throw new InvalidOperationException("The revised postcondition must change both contract digests for the same DLL.");
interfaceDigest = revisedInterface;
ExtractCaller();
var incompatible = Execute(fixedCaller);
if (incompatible.Code != 1 || !incompatible.Output.Contains("ExampleProof.correctness", StringComparison.Ordinal) ||
    !incompatible.Output.Contains("exactIncrement", StringComparison.Ordinal) || File.Exists(callerReport))
    throw new InvalidOperationException("Unexpected fixed caller result under the revised postcondition: " +
        incompatible.Output);
File.WriteAllText(callerProof, callerSource);
Run([.. cli, "verify", callerArtifact, "--proof", callerProof, "--proof-root", callerPackage,
    "--theorem", "ExampleProof.correctness"]);
var revisedReport = JsonSerializer.Deserialize<JsonElement>(File.ReadAllText(callerReport));
var import = revisedReport.GetProperty("imports").EnumerateArray().Single();
if (revisedReport.GetProperty("theorem").GetString() != "ExampleProof.correctness" ||
    import.GetProperty("interfaceDigest").GetString() != revisedInterface ||
    import.GetProperty("implementationSha256").GetString() != unchangedImplementation)
    throw new InvalidOperationException("The weaker caller receipt did not bind the revised contract and unchanged DLL.");
Console.WriteLine("PASS a revised imported contract invalidates the cached exact increment and admits the weaker caller");
completed.CompleteCase("core.revised-contract");

completed.Finish();

partial class Program
{
    static void RejectPostAuditMutations(string assembly, string output, string package, string proof,
        string publishedSource, string sidecar, ExportCaseLedger completed)
    {
        const string auditSource = """
import Lean
import CIL.Safety.Linking
import CIL.Interface.Closure
open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let .thmInfo author <- getConstInfo `LibProof.correctness | throwError "Expected an export theorem"
  unless author.levelParams.isEmpty do throwError "Export theorem must have a closed statement"
  let expected <- Lean.Elab.Term.elabType (<- `(@_root_.CIL.Safety.MethodContract.Holds _ _
    _root_.ImportFixture.addOne _root_.Extracted.program 0))
  unless <- isDefEq author.type expected do throwError "Export theorem does not have the exact canonical Holds statement"
theorem LeanCILExportAudit.certified : @_root_.CIL.Safety.MethodContract.Holds _ _
    _root_.ImportFixture.addOne _root_.Extracted.program 0 := _root_.LibProof.correctness
theorem LeanCILExportAudit.closed : _root_.CIL.Safety.Closed _root_.Extracted.program :=
  _root_.CIL.Safety.Closed.of_check (by decide +kernel)
theorem LeanCILExportAudit.noImports : _root_.Extracted.imports = [] := rfl
theorem LeanCILExportAudit.noStaticSites :
    _root_.Extracted.program.all (fun body => body.staticSites.isEmpty) = true := by decide +kernel
""";
        Dictionary<string, string> original = new[] { proof, publishedSource, sidecar }
            .ToDictionary(path => path, Sha, StringComparer.Ordinal);
        foreach (bool compiled in new[] { false, true })
        {
            using Program verification = new() { freshLibrary = true };
            bool callbackRan = false;
            ConsumerExportAudit audit = new(auditSource, (session, module, leanPath, audited) =>
            {
                string target;
                if (compiled)
                {
                    string relative = module.Replace('.', Path.DirectorySeparatorChar) + ".olean";
                    string[] artifacts = leanPath.Split(Path.PathSeparator).Select(directory => Path.Combine(directory, relative))
                        .Where(File.Exists).Distinct(StringComparer.Ordinal).ToArray();
                    if (artifacts.Length != 1)
                        throw new InvalidOperationException("Expected exactly one checked export wrapper artifact.");
                    target = artifacts[0];
                }
                else target = Within(session, Path.GetRelativePath(package, proof));
                if (!File.Exists(target)) throw new InvalidOperationException("Missing checked export mutation target: " + target);
                File.AppendAllText(target, "\npost-audit-mutation\n");
                callbackRan = true;
            });
            ConsumerRequest request = new(assembly, output, proof, "LeanCILExportAudit.certified", null, ExportAudit: audit);
            ConsumerOutcome outcome = verification.VerifyConsumerRequests(package, [request], null, batch: false)[0];
            string expected = compiled ? "Compiled artifacts changed during contract export audit"
                : "Sources changed during contract export audit";
            if (!callbackRan || outcome.Report is not null || outcome.Error?.Message != expected ||
                File.Exists(Path.Combine(output, "verified.json")))
                throw new InvalidOperationException("Post-callback export mutation did not fail its exact integrity guard: " + outcome.Error);
            if (original.Any(pair => !File.Exists(pair.Key) || Sha(pair.Key) != pair.Value))
                throw new InvalidOperationException("Post-callback export mutation changed original proof, published source or sidecar bytes.");
            completed.CompleteCase(compiled ? "audit.wrapper-artifact" : "audit.proof-source");
            Console.WriteLine("PASS post-callback export " + (compiled ? "compiled artifact" : "source") + " mutation rejects without a report");
        }
    }
}
