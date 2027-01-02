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
using System.Text;
using System.Text.Json;

if (args is not [_, _] and not [_, _, "--check-fallbacks"])
    throw new ArgumentException(
        "Usage: CheckPublishedRelease.cs <public-release-tag> <trusted-package-sha256> [--check-fallbacks]");
PublishedRelease.RequireLocal(Environment.GetEnvironmentVariable("CI"),
    Environment.GetEnvironmentVariable("GITHUB_ACTIONS"));
using var client = new HttpClient { MaxResponseContentBufferSize = 64 << 20 };
var result = await PublishedRelease.Check(args[0], args[1], client.GetByteArrayAsync, RunCommand,
    checkFallbacks: args.Length == 3);
Console.WriteLine(JsonSerializer.Serialize(result, Json));

static string RunCommand(ProcessStartInfo start)
{
    start.RedirectStandardOutput = true;
    using var process = Process.Start(start) ?? throw new IOException("Could not start " + start.FileName);
    var stdout = ForwardOutput(process.StandardOutput);
    var diagnostics = new StringBuilder();
    // The tool reports download attempts and fallback reasons on stderr, even with a JSON report.
    if (start.RedirectStandardError)
        while (process.StandardError.ReadLine() is { } line)
        {
            Console.Error.WriteLine(line);
            diagnostics.Append(line).Append('\n');
        }
    stdout.GetAwaiter().GetResult();
    process.WaitForExit();
    if (process.ExitCode != 0)
        throw new InvalidOperationException(
            $"{start.FileName} {start.ArgumentList[0]} exited with {process.ExitCode}.");
    return diagnostics.ToString();
}

static async Task ForwardOutput(StreamReader output)
{
    while (await output.ReadLineAsync() is { } line)
        Console.Error.WriteLine(line);
}
