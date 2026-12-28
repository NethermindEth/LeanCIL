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
var (key, _) = verifier.LibraryIdentity(CommonInputs());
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

void Reject(string label, CertifiedReleaseAsset candidate)
{
    var staging = Path.Combine(root, label + "-staging");
    var cached = Path.Combine(root, label + "-cache");
    try { verifier.InstallReleasedLibrary(archive, staging, cached, candidate); }
    catch (Exception error) when (error is IOException or InvalidDataException or InvalidOperationException)
    {
        if (Directory.Exists(cached)) throw new Exception("Rejected release published a cache entry");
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
