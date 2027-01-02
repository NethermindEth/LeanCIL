#!/usr/bin/env dotnet
#:property PublishAot=false
#:include Verification/Verification.cs
#:include Checking/DeepChecks.cs
#:include Checking/FailureReports.cs
#:include Checking/LeanDiagnostics.cs
#:include Checking/BindingImage.cs
#:include Checking/DeepCheckInputs.cs
#:include CI/ReleaseProducer.cs

using System.IO.Compression;
using System.Text.Json;

if (args is ["--release-tag"] or ["--key"])
{
    var common = CommonInputs(libraryOnly: true);
    var probeSourceKey = LibrarySourceKey(common);
    var probeRuntime = System.Runtime.InteropServices.RuntimeInformation.RuntimeIdentifier;
    var probeTag = MainReleaseTag(probeSourceKey);
    Console.WriteLine($"source-key={probeSourceKey}");
    Console.WriteLine($"runtime={probeRuntime}");
    Console.WriteLine($"release-tag={probeTag}");
    Console.WriteLine($"descriptor-name={ReleaseDescriptorName(probeRuntime)}");
    if (args is ["--key"])
    {
        using var probe = new Program();
        var (probeKey, _) = probe.LibraryIdentity(common);
        Console.WriteLine($"library-key={probeKey}");
        Console.WriteLine($"archive-name={ReleaseAssetName(probeRuntime, probeKey)}");
    }
    return;
}
var workflow = args is ["--workflow"];
if (workflow)
    args = ["artifacts/certified-library", Environment.GetEnvironmentVariable("MANIFEST_SHA256") ?? "",
        Environment.GetEnvironmentVariable("RELEASE_TAG") ?? "", "artifacts/release"];
if (args is not [_, _, _, _])
    throw new ArgumentException("Usage: PackageCertifiedLibrary.cs --release-tag | --key | --workflow | " +
        "<certified-directory> <trusted-manifest-sha256> <release-tag> <output-directory>");
var directory = Path.GetFullPath(args[0]);
var digest = args[1];
var tag = args[2];
var output = Path.GetFullPath(args[3]);
using var verifier = new Program();
var (key, sources) = verifier.LibraryIdentity(CommonInputs(libraryOnly: true));
var runtime = System.Runtime.InteropServices.RuntimeInformation.RuntimeIdentifier;
var archiveName = ReleaseAssetName(runtime, key);
var asset = new CertifiedReleaseAsset(workflow ? 2 : 1, tag, runtime, key, archiveName, 1, new string('0', 64), digest)
{
    Provenance = workflow ? WorkflowProvenance(LibrarySourceKey(sources)) : null
};
if (!ValidReleaseAsset(asset, key))
    throw new ArgumentException("Invalid release tag, producer digest or workflow provenance");
if (verifier.ReplayPreparedLibrary(directory, digest) is null)
    throw new InvalidDataException("Release input does not match the authenticated producer or current sources");
Directory.CreateDirectory(output);
var archive = Path.Combine(output, archiveName);
var descriptor = Path.Combine(output, ReleaseDescriptorName(runtime));
if (File.Exists(archive) || File.Exists(descriptor))
    throw new IOException("Release output already exists");
var staged = Path.Combine(Path.GetTempPath(), "leancil-release-check-" + Guid.NewGuid().ToString("N"));
try
{
    ZipFile.CreateFromDirectory(directory, archive, CompressionLevel.Optimal, false);
    // Validate the bytes actually archived, not a second reading of a possibly changing source tree.
    ZipFile.ExtractToDirectory(archive, staged);
    if (!ValidCertifiedLibrary(staged, digest, key, sources))
        throw new InvalidDataException("Certified library changed while archiving");
    asset = asset with { ArchiveBytes = new FileInfo(archive).Length, ArchiveSha256 = Sha(archive) };
    if (!ValidReleaseAsset(asset, key)) throw new InvalidDataException("Release archive exceeds size limit");
    File.WriteAllText(descriptor, JsonSerializer.Serialize(asset, Json));
    Console.WriteLine("Release asset: " + archive);
    Console.WriteLine("Package-pinned descriptor: " + descriptor);
}
finally
{
    if (Directory.Exists(staged)) Directory.Delete(staged, true);
}
