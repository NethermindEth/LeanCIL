#!/usr/bin/env dotnet
#:property PublishAot=false
#:include Verification/Verification.cs
#:include Checking/DeepChecks.cs
#:include Checking/FailureReports.cs
#:include Checking/LeanDiagnostics.cs
#:include Checking/BindingImage.cs
#:include Checking/DeepCheckInputs.cs
#:include CI/ReleasePublication.cs
#:include CI/ReleaseProducer.cs

using System.Diagnostics;

static string Input(string name) => Environment.GetEnvironmentVariable(name) is { Length: > 0 } value
    ? value : throw new InvalidDataException("Missing input " + name);

static GitHubReleases Releases() => new(Input("GITHUB_REPOSITORY"), Input("GH_TOKEN"),
    new SocketsHttpHandler { AllowAutoRedirect = false, UseCookies = false });

var source = LibrarySourceKey(CommonInputs(libraryOnly: true));
var plan = ReleasePlan.For(source, Input("GITHUB_REF"), Input("GITHUB_EVENT_NAME"),
    Environment.GetEnvironmentVariable("INPUT_TAG"));
const string assets = "artifacts/release";
const string packages = "artifacts/tool-package";
switch (args)
{
    case ["plan"]:
        var needed = true;
        if (plan.MainPush)
        {
            using var releases = Releases();
            needed = !await releases.Complete(plan);
            if (!needed) Console.WriteLine($"Certified libraries for {plan.Tag} are already published.");
        }
        File.AppendAllLines(Input("GITHUB_OUTPUT"), plan.Outputs(needed));
        return 0;
    case ["pack"]:
        if (plan.Tag != Input("RELEASE_TAG") || plan.Version != Input("PACKAGE_VERSION"))
            throw new InvalidDataException("Package identity differs from the planned release.");
        var libraries = plan.CheckLibraries(assets, WorkflowProvenance(source));
        using (var pack = Process.Start(new ProcessStartInfo("dotnet")
        {
            ArgumentList =
            {
                "pack", "Extractor/Extractor.csproj", "-c", "Release",
                "-p:CertifiedLibraryReleaseDirectory=" + Path.GetFullPath(assets),
                "-p:RepositoryCommit=" + libraries.Provenance.SourceRevision,
                "-p:PackageVersion=" + plan.Version, "--output", packages
            }
        })!)
        {
            await pack.WaitForExitAsync();
            if (pack.ExitCode != 0) return pack.ExitCode;
        }
        libraries.WithTool(packages);
        return 0;
    case ["publish"]:
        if (!plan.Publish || plan.Tag != Input("RELEASE_TAG") || source != Input("SOURCE_KEY"))
            throw new InvalidDataException("Publication requires the planned main push or release tag.");
        var release = plan.CheckLibraries(assets, WorkflowProvenance(source));
        using (var releases = Releases())
            await releases.Publish(plan, release.Provenance.SourceRevision, release.WithTool(packages));
        return 0;
    default:
        throw new ArgumentException("Expected plan, pack or publish.");
}
