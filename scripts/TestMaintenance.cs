#!/usr/bin/env dotnet
#:property PublishAot=false
#:include Verification/FixtureFailures.cs

using System.Diagnostics;
using System.Text.Json;

// The two jobs cannot read the checkout. Compile their actual programs with an offline test entry point.
var scratch = Directory.CreateTempSubdirectory("LeanCIL maintenance ");
try
{
    using var pin = JsonDocument.Parse(File.ReadAllText("global.json"));
    var version = pin.RootElement.GetProperty("sdk").GetProperty("version").GetString();
    foreach (var name in new[] { "cache-cleanup", "proof-cost-status" })
    {
        var yaml = File.ReadAllText(".github/workflows/" + name + ".yml").ReplaceLineEndings("\n");
        if (yaml.Contains("actions/checkout") || yaml.Contains("download-artifact") ||
            !yaml.Contains("working-directory: ${{ runner.temp }}") ||
            !yaml.Contains("shell: dotnet run --file \"{0}\"") ||
            !yaml.Contains($"dotnet-version: '{version}'"))
            throw new InvalidDataException("The maintenance job must run the workflow's own C# with the pinned SDK.");
        var body = yaml.Split("        run: |\n").Skip(1).Single();
        var source = body.Split('\n').Select(line => line.Length == 0 ? "" :
            line.StartsWith("          ", StringComparison.Ordinal) ? line[10..] :
                throw new InvalidDataException("Unexpected step after the maintenance program"));
        File.WriteAllLines(Path.Combine(scratch.FullName, name + ".cs"), source);
    }

    File.Copy("scripts/Verification/FixtureFailures.cs", Path.Combine(scratch.FullName, "FixtureFailures.cs"));
    var entry = Path.Combine(scratch.FullName, "Maintenance.cs");
    File.WriteAllText(entry, """
        #!/usr/bin/env dotnet
        #:property PublishAot=false
        #:property StartupObject=MaintenanceTests
        #:include FixtureFailures.cs
        #:include cache-cleanup.cs
        #:include proof-cost-status.cs

        """ + File.ReadAllText("scripts/CI/MaintenanceTests.cs"));
    var start = new ProcessStartInfo("dotnet")
    {
        ArgumentList =
        {
            "run", "--file", entry, "-p:EnforceCodeStyleInBuild=true",
            "-p:GenerateDocumentationFile=true", "-p:WarningsAsErrors=IDE0005"
        }
    };
    start.Environment.Remove("GH_TOKEN");
    start.Environment.Remove("GITHUB_TOKEN");
    using var child = Process.Start(start) ?? throw new IOException("Could not start the maintenance tests.");
    child.WaitForExit();
    return child.ExitCode;
}
finally
{
    scratch.Delete(recursive: true);
}
