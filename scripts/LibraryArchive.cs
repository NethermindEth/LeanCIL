#!/usr/bin/env dotnet
#:property PublishAot=false
#:include CI/CertifiedLibraryArchive.cs
#:include CI/ParallelZstandardStream.cs
#:include CI/CertifiedLibraryDonor.cs
#:include Verification/Verification.cs
#:include Checking/DeepChecks.cs
#:include Checking/FailureReports.cs
#:include Checking/LeanDiagnostics.cs
#:include Checking/BindingImage.cs
#:include Checking/DeepCheckInputs.cs

static string Input(string key) => Environment.GetEnvironmentVariable(key) is { Length: > 0 } value
    ? value : throw new InvalidDataException("Missing " + key);

switch (args)
{
    case ["pack", var source, var archive, var manifest]:
        var digest = CertifiedLibraryArchive.Pack(source, archive, manifest);
        Console.WriteLine(CertifiedLibraryDonor.ArchiveDigestLine + digest);
        if (Environment.GetEnvironmentVariable("GITHUB_OUTPUT") is { Length: > 0 } output)
            File.AppendAllText(output, "archive-sha256=" + digest + "\n");
        break;
    case ["restore", var download, var destination, var manifest, var archiveDigest]:
        CertifiedLibraryArchive.Restore(download, destination, manifest, archiveDigest);
        break;
    case ["restore-required"]:
        CertifiedLibraryArchive.RestoreRequired(Input("DOWNLOAD"), Input("DESTINATION"),
            Input("MANIFEST"), Input("ARCHIVE"));
        break;
    default:
        throw new ArgumentException("Usage: LibraryArchive.cs pack <source> <archive> <manifest-sha256> | " +
            "restore <download> <destination> <manifest-sha256> <archive-sha256-or-empty> | restore-required");
}
