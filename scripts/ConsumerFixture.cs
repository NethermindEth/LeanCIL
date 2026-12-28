#!/usr/bin/env dotnet
#:property PublishAot=false

using System.Diagnostics;
using System.Security.Cryptography;
using System.Text.Json;

// Exercise the reusable workflow with a local dependency at the exact verifier commit.
static string Input(string key) => Environment.GetEnvironmentVariable(key) is { Length: > 0 } value
    ? value : throw new InvalidDataException("Missing input " + key);

static int Build()
{
    var verifier = Input("LEANCIL_ROOT");
    var revision = Input("LEANCIL_REVISION");
    const string proofs = "Examples/Gates/Proofs";
    File.Copy(Path.Combine(verifier, "lean-toolchain"), Path.Combine(proofs, "lean-toolchain"), overwrite: true);
    File.WriteAllText(Path.Combine(proofs, "lakefile.toml"), $$"""
        name = "arithmetic"
        [[require]]
        name = "leancil"
        git = {{JsonSerializer.Serialize(verifier)}}
        rev = {{JsonSerializer.Serialize(revision)}}
        [[lean_lib]]
        name = "SumContract"
        """);
    using var update = Process.Start(new ProcessStartInfo("lake")
    {
        WorkingDirectory = proofs, ArgumentList = { "update" }, UseShellExecute = false
    }) ?? throw new InvalidOperationException("Could not resolve the fixture package.");
    update.WaitForExit();
    return update.ExitCode;
}

// The worker must still have the rejected assembly, at the path recorded by the extraction.
static bool CheckAssembly()
{
    if (!File.Exists("Examples/Gates/leancil.gates.json")) return false;
    using var results = JsonDocument.Parse(File.ReadAllBytes(Input("LEANCIL_RESULTS")));
    var rejected = results.RootElement.GetProperty("rows").EnumerateArray()
        .Single(row => row.GetProperty("status").GetString() == "rejected");
    var directory = rejected.GetProperty("output").GetString()!;
    using var identity = JsonDocument.Parse(File.ReadAllBytes(Path.Combine(directory, "identity.json")));
    var assembly = identity.RootElement.GetProperty("assemblyPath").GetString()!;
    using var stream = File.OpenRead(Path.Combine(directory, assembly));
    return Convert.ToHexString(SHA256.HashData(stream)).Equals(
        identity.RootElement.GetProperty("assemblySha256").GetString(), StringComparison.OrdinalIgnoreCase);
}

// A strong rejection proves a counterexample about the very same statement as the positive row.
static bool CheckReport()
{
    using var report = JsonDocument.Parse(File.ReadAllBytes(Input("REPORT")));
    var root = report.RootElement;
    if (!root.GetProperty("passed").GetBoolean() || root.GetProperty("revision").GetString() != Input("GITHUB_SHA"))
        return false;
    var catalogs = root.GetProperty("catalogs");
    if (catalogs.GetArrayLength() != 1) return false;
    var rows = catalogs[0].GetProperty("results").GetProperty("rows");
    return rows.GetArrayLength() == 2 &&
        rows[0].GetProperty("id").GetString() == "add/scalar/production" &&
        rows[0].GetProperty("status").GetString() == "verified" &&
        rows[1].GetProperty("id").GetString() == "add/scalar/subtract" &&
        rows[1].GetProperty("status").GetString() == "rejected" &&
        rows[1].GetProperty("refutation").GetProperty("status").GetString() == "verified" &&
        rows[1].GetProperty("statement").GetProperty("status").GetString() == "same" &&
        rows[1].GetProperty("program").GetString() == "passed";
}

static bool ArtifactId(string id) => id.Length > 0 && id[0] != '0' && id.All(char.IsAsciiDigit);

try
{
    if (args is ["build"]) return Build();
    bool passed = args switch
    {
        ["after-group"] => CheckAssembly(),
        ["report-id"] => ArtifactId(Input("REPORT")),
        ["report"] => CheckReport(),
        _ => throw new ArgumentException("Expected build, after-group, report-id or report.")
    };
    if (passed) return 0;
    Console.Error.WriteLine($"Consumer fixture {args[0]} check failed.");
}
catch (Exception error)
{
    Console.Error.WriteLine(error);
}
return 1;
