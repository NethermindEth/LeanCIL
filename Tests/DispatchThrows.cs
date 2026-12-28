using System.Text.Json;

partial class Program
{
    // These callers enter the extracted method set only in the tail-prefixed dispatch fixtures.
    static void CheckDispatchThrow(string assembly, string entry, string helper, string exception)
    {
        var directory = Path.GetDirectoryName(assembly)!;
        var manifest = Path.Combine(directory, "dispatch.json");
        var output = Path.Combine(directory, "blockers.json");
        File.WriteAllText(manifest, JsonSerializer.Serialize(new
        {
            entries = new[] { new { signature = entry, profile = "scalar" } }
        }));
        Run(["dotnet", ExtractorPath, "blockers", assembly, "--manifest", manifest, "--output", output]);
        using var report = JsonDocument.Parse(File.ReadAllText(output));
        var caller = report.RootElement.GetProperty("entries")[0];
        var site = caller.GetProperty("foldedThrows").EnumerateArray().Single();
        if (site.GetProperty("method").GetString() != helper ||
            site.GetProperty("constructor").GetString() != $"System.Void System.{exception}::.ctor()" ||
            !site.GetProperty("alwaysReadsResource").GetBoolean())
            throw new InvalidOperationException($"Wrong default-message construction in {output}: {site}.");
    }
}
