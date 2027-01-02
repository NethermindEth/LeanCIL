#!/usr/bin/env dotnet
#:property PublishAot=false
#:include ../scripts/Verification/Verification.cs
#:include ../scripts/Checking/DeepChecks.cs
#:include ../scripts/Checking/FailureReports.cs
#:include ../scripts/Checking/LeanDiagnostics.cs
#:include ../scripts/Checking/BindingImage.cs
#:include ../scripts/Checking/DeepCheckInputs.cs

using System.IO.Compression;
using System.Text.Json;

if (args is ["--roundtrip", var bundle, var cacheRoot])
    args = [Directory.GetFiles(bundle, "*.zip").Single(),
        Directory.GetFiles(bundle, "certified-library-release.*.json").Single(), cacheRoot];
if (args is [var releasedArchive, var releasedDescriptor, var releasedCache])
{
    using var receiver = new Program();
    var releasedAsset = JsonSerializer.Deserialize<CertifiedReleaseAsset>(File.ReadAllBytes(releasedDescriptor))!;
    var (releasedKey, releasedSources) = receiver.LibraryIdentity(CommonInputs());
    var cached = Path.Combine(Path.GetFullPath(releasedCache), releasedKey);
    if (Directory.Exists(cached)) throw new IOException("Roundtrip destination already exists");
    receiver.InstallReleasedLibrary(releasedArchive, cached + ".staging", cached, releasedAsset);
    if (!receiver.CertifiedLocalLibrary(cached, releasedKey) ||
        !ValidCertifiedLibrary(cached, releasedAsset.ManifestSha256, releasedKey, releasedSources))
        throw new Exception("Release roundtrip lost source/artifact binding or local authentication");
    Console.WriteLine("PASS real release archive validates, independently replays and installs authenticated cache");
    return;
}
if (args.Length != 0) throw new ArgumentException("Expected no arguments or archive, descriptor and cache directory");

var root = At("artifacts/LibraryRelease-" + Guid.NewGuid().ToString("N"));
Directory.CreateDirectory(root);
using var verifier = new Program();
var (key, sources) = verifier.LibraryIdentity(CommonInputs(libraryOnly: true));
var runtime = System.Runtime.InteropServices.RuntimeInformation.RuntimeIdentifier;
var archive = Path.Combine(root, "library.zip");
File.WriteAllText(archive, "not an archive");
var asset = new CertifiedReleaseAsset(1, "v0.1.0", runtime, key, ReleaseAssetName(runtime, key),
    new FileInfo(archive).Length, Sha(archive), new string('a', 64));
if (!ValidReleaseAsset(asset, key)) throw new Exception("Valid package descriptor rejected");
CertifiedReleaseAsset[] invalid =
[
    asset with { Schema = 2 }, asset with { Runtime = "another-runtime" },
    asset with { LibraryKey = new string('0', 64) }, asset with { Tag = "../../main" },
    asset with { Tag = "" }, asset with { Archive = "../library.zip" },
    asset with { ArchiveBytes = -1 }, asset with { ArchiveSha256 = "" },
    asset with { ManifestSha256 = new string('g', 64) },
    JsonSerializer.Deserialize<CertifiedReleaseAsset>("{\"Schema\":1}")!
];
if (invalid.Any(candidate => ValidReleaseAsset(candidate, key)))
    throw new Exception("Invalid package descriptor accepted");
Console.WriteLine("PASS release descriptors bind schema, runtime, source/toolchain key, tag, name and digests");

void Reject(string label, CertifiedReleaseAsset candidate, bool beforeExtraction = false)
{
    var staging = Path.Combine(root, label + "-staging");
    var cached = Path.Combine(root, label + "-cache");
    try { verifier.InstallReleasedLibrary(archive, staging, cached, candidate); }
    catch (Exception error) when (error is IOException or InvalidDataException or InvalidOperationException)
    {
        if (Directory.Exists(cached)) throw new Exception("Rejected release published a cache entry");
        if (beforeExtraction && (Directory.Exists(staging) ||
            error is not InvalidDataException { Message: "Release archive identity or integrity mismatch" }))
            throw new Exception("Expected rejection before extracting the archive", error);
        Console.WriteLine("PASS release rejects " + label);
        return;
    }
    throw new Exception("Invalid release accepted: " + label);
}
Reject("changed-archive-digest", asset with { ArchiveSha256 = new string('0', 64) });
Reject("changed-archive-size", asset with { ArchiveBytes = asset.ArchiveBytes + 1 });
File.Delete(archive);
using (var zip = ZipFile.Open(archive, ZipArchiveMode.Create))
using (var writer = new StreamWriter(zip.CreateEntry("../escaped.txt").Open())) writer.Write("escape");
asset = asset with { ArchiveBytes = new FileInfo(archive).Length, ArchiveSha256 = Sha(archive) };
Reject("path-traversal", asset);
if (File.Exists(Path.Combine(root, "escaped.txt"))) throw new Exception("Archive escaped extraction directory");
File.Delete(archive);
using (var zip = ZipFile.Open(archive, ZipArchiveMode.Create))
using (var writer = new StreamWriter(zip.CreateEntry("cache-manifest.json").Open())) writer.Write("{}");
asset = asset with { ArchiveBytes = new FileInfo(archive).Length, ArchiveSha256 = Sha(archive) };
Reject("self-described-manifest", asset);

var (defaultDescriptor, isDefaultExplicit) = ResolveReleaseDescriptor(root, runtime, null);
if (defaultDescriptor != Path.Combine(root, ReleaseDescriptorName(runtime)) || isDefaultExplicit)
    throw new Exception("Default release descriptor resolution drifted");
var customDescriptor = Path.Combine(root, "pinned-descriptor.json");
var (resolvedCustom, isCustomExplicit) = ResolveReleaseDescriptor(root, runtime, customDescriptor);
if (resolvedCustom != Path.GetFullPath(customDescriptor) || !isCustomExplicit)
    throw new Exception("Explicit LEANCIL_CERTIFIED_LIBRARY_DESCRIPTOR file resolution drifted");
var descriptorDir = Path.Combine(root, "pinned-descriptors");
Directory.CreateDirectory(descriptorDir);
var (resolvedDir, isDirExplicit) = ResolveReleaseDescriptor(root, runtime, descriptorDir);
if (resolvedDir != Path.Combine(Path.GetFullPath(descriptorDir), ReleaseDescriptorName(runtime)) || !isDirExplicit)
    throw new Exception("Explicit LEANCIL_CERTIFIED_LIBRARY_DESCRIPTOR directory resolution drifted");
var sourceKey = LibrarySourceKey(CommonInputs(libraryOnly: true));
var mainTag = MainReleaseTag(sourceKey);
void CheckDownloadPins(CertifiedReleaseAsset pin, CertifiedReleaseAsset tagged, ReleaseProvenance producer)
{
    // The proof session starts with all verifier inputs. Installation uses only the library inputs.
    var (sessionKey, sessionSources) = verifier.LibraryIdentity(CommonInputs());
    var path = Path.Combine(root, "download-pin.json");
    void CheckPin(CertifiedReleaseAsset candidate, bool accepted)
    {
        File.WriteAllText(path, JsonSerializer.Serialize(candidate, Json));
        try
        {
            var loaded = ReadReleasePin(path, sessionKey, sessionSources);
            if (!accepted || loaded != candidate || ReadReleasePin(path, key, sources) != candidate)
                throw new Exception("Unexpected download pin acceptance or disagreement between library identities");
        }
        catch (InvalidDataException) when (!accepted) { }
    }

    CheckPin(asset, true);
    if (File.ReadAllText(path).Contains("Provenance", StringComparison.Ordinal))
        throw new Exception("A local schema 1 descriptor advertised workflow provenance");
    CheckPin(pin, true);
    CheckPin(tagged, true);
    CheckPin(tagged with { Provenance = tagged.Provenance! with { EventName = "workflow_dispatch" } }, true);
    CheckPin(tagged with { Provenance = producer }, false);
    var fork = producer with { WorkflowRef = producer.WorkflowRef.Replace("NethermindEth", "fork") };
    CheckPin(pin with { Provenance = fork }, false);
    var dispatch = producer with { EventName = "workflow_dispatch" };
    var branch = dispatch with { WorkflowRef = dispatch.WorkflowRef.Replace("heads/main", "heads/feature") };
    foreach (var manual in new[] { dispatch, branch })
    {
        var bundle = tagged with { Provenance = manual };
        if (!CompatibleReleaseAsset(bundle, key, sources))
            throw new Exception("Manual bundle failed the local roundtrip check");
        CheckPin(bundle, false);
        CheckPin(pin with { Provenance = manual }, false);
    }
    var malformed = JsonSerializer.Deserialize<ReleaseProvenance>("{}")!;
    if (malformed.OfficialFor(mainTag)) throw new Exception("Missing workflow accepted");
    CheckPin(pin with { Provenance = malformed }, false);
    CheckPin(pin with { Provenance = producer with { LeanToolchain = "unrelated" } }, false);
    var otherSources = tagged.Provenance! with { SourceKey = new string('a', 64) };
    CheckPin(tagged with { Provenance = otherSources }, false);
}

void CheckProvenance()
{
    var revision = new string('b', 40);
    const string workflow = "NethermindEth/LeanCIL/.github/workflows/release-library.yml@";
    var producer = new ReleaseProvenance(revision, sourceKey, File.ReadAllText(At("lean-toolchain")).Trim(),
        workflow + "refs/heads/main", revision, "123", "push");
    var pin = asset with { Schema = 2, Tag = mainTag, Provenance = producer };
    var versioned = producer with { WorkflowRef = workflow + "refs/tags/v1.0.0" };
    var tagged = pin with { Tag = "v1.0.0", Provenance = versioned };
    var prior = new string('c', 40);
    bool Compatible(CertifiedReleaseAsset candidate) => CompatibleReleaseAsset(candidate, key, sources);
    var decoded = JsonSerializer.Deserialize<CertifiedReleaseAsset>(JsonSerializer.Serialize(pin, Json))!;
    CheckDownloadPins(pin, tagged, producer);
    if (decoded != pin || !producer.OfficialFor(mainTag) || !Compatible(pin) || !Compatible(tagged) ||
        !Compatible(pin with { Provenance = producer with { SourceRevision = prior, WorkflowSha = prior } }))
        throw new Exception("Rejected a compatible release or lost provenance in transit");

    ReleaseProvenance[] invalidProducers =
    [
        producer with { SourceRevision = "abcd", WorkflowSha = "abcd" },
        producer with { SourceRevision = new string('B', 40), WorkflowSha = new string('B', 40) },
        producer with { EventName = "pull_request" }, producer with { RunId = "01" },
        producer with { LeanToolchain = " leanprover/lean4:v4.0.0" }, producer with { LeanToolchain = "a\nb" },
        producer with { WorkflowSha = prior }, producer with { RunId = "0" }, producer with { RunId = "1a" },
        producer with { WorkflowRef = workflow + "refs/heads/" }, producer with { WorkflowRef = "unrelated" },
        producer with { SourceKey = null! }, producer with { LeanToolchain = "" },
        JsonSerializer.Deserialize<ReleaseProvenance>("{}")!
    ];
    if (invalidProducers.Any(bad => ValidReleaseAsset(pin with { Provenance = bad }, key)) ||
        Compatible(pin with { Schema = 1 }) || Compatible(pin with { Schema = 3 }) ||
        Compatible(pin with { Provenance = null }) || Compatible(tagged with { Tag = "v1.0.1" }) ||
        Compatible(pin with { Tag = MainReleaseTag(new string('a', 64)) }))
        throw new Exception("Invalid release provenance accepted");

    // Use a version tag so a source mismatch cannot be rejected just by the main tag's key prefix.
    var differentKey = tagged with { Provenance = versioned with { SourceKey = new string('a', 64) } };
    var differentPin = pin with { Provenance = producer with { LeanToolchain = "leanprover/lean4:v0.1.0" } };
    foreach (var mismatch in new[] { differentKey, differentPin })
    {
        if (!ValidReleaseAsset(mismatch, key) || Compatible(mismatch))
            throw new Exception("Expected a structurally valid descriptor with incompatible local sources");
        Reject("different-" + mismatch.Tag, mismatch, beforeExtraction: true);
    }
    Console.WriteLine("PASS workflow descriptors bind revision, workflow, run, framework sources and Lean pin");
}

CheckProvenance();

if (mainTag != $"certified-library-{sourceKey[..12]}" ||
    !ValidReleaseAsset(asset with { Tag = mainTag }, key))
    throw new Exception("Main certified library release tag is not accepted by release validation");
var sourceKeyProbe = Run(["dotnet", "run", "--file", At("scripts/PackageCertifiedLibrary.cs"), "--", "--release-tag"]);
if (!sourceKeyProbe.Contains($"source-key={sourceKey}", StringComparison.Ordinal) ||
    !sourceKeyProbe.Contains($"release-tag={mainTag}", StringComparison.Ordinal))
    throw new Exception("PackageCertifiedLibrary --release-tag did not report expected source key:\n" +
        sourceKeyProbe);
var keyProbe = Run(["dotnet", "run", "--file", At("scripts/PackageCertifiedLibrary.cs"), "--", "--key"]);
if (!keyProbe.Contains($"source-key={sourceKey}", StringComparison.Ordinal) ||
    !keyProbe.Contains($"library-key={key}", StringComparison.Ordinal) ||
    !keyProbe.Contains($"release-tag={mainTag}", StringComparison.Ordinal))
    throw new Exception("PackageCertifiedLibrary --key did not report expected library identity:\n" + keyProbe);
Console.WriteLine("PASS release descriptor file/directory override and source-key tags validate");
