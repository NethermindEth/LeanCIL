#!/usr/bin/env dotnet
#:property PublishAot=false
#:include Verification/Verification.cs
#:include Checking/DeepChecks.cs
#:include Checking/FailureReports.cs
#:include Checking/LeanDiagnostics.cs
#:include Checking/BindingImage.cs
#:include Checking/DeepCheckInputs.cs
#:include CI/ReleasePublication.cs
#:include CI/PublishedRelease.cs

using System.Diagnostics;
using System.Text.Json;

if (args is not [var tag, var digest])
    throw new ArgumentException("Usage: CheckPublishedRelease.cs <public-release-tag> <trusted-package-sha256>");
PublishedRelease.RequireLocal(Environment.GetEnvironmentVariable("CI"),
    Environment.GetEnvironmentVariable("GITHUB_ACTIONS"));
using var client = new HttpClient { MaxResponseContentBufferSize = 64 << 20 };
var result = await PublishedRelease.Check(tag, digest, client.GetByteArrayAsync, RunCommand);
Console.WriteLine(JsonSerializer.Serialize(result, Json));

static void RunCommand(ProcessStartInfo start)
{
    start.RedirectStandardOutput = true;
    using var process = Process.Start(start) ?? throw new IOException("Could not start " + start.FileName);
    process.StandardOutput.BaseStream.CopyTo(Console.OpenStandardError());
    process.WaitForExit();
    if (process.ExitCode != 0)
        throw new InvalidOperationException(
            $"{start.FileName} {start.ArgumentList[0]} exited with {process.ExitCode}.");
}
