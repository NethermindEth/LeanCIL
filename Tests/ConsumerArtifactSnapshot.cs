#!/usr/bin/env dotnet
#:property PublishAot=false
#:include ../scripts/Verification/Verification.cs
#:include ../scripts/Checking/DeepChecks.cs
#:include ../scripts/Checking/FailureReports.cs
#:include ../scripts/Checking/BindingImage.cs
#:include ../scripts/Checking/DeepCheckInputs.cs
#:include ../scripts/Consumer/ConsumerVerification.cs
#:include ../scripts/Checking/LeanDiagnostics.cs
#:include ../scripts/Checking/LibraryAudit.cs

using System.Text.Json;

var root = Path.Combine(Path.GetTempPath(), "leancil-consumer-snapshot-" + Guid.NewGuid().ToString("N"));
Directory.CreateDirectory(root);
try
{
    var path = Path.Combine(root, "Proof.olean");
    foreach (var suffix in new[] { "", ".private", ".server", ".unexpected" })
        File.WriteAllText(path + suffix, "checked " + suffix);
    File.WriteAllText(Path.Combine(root, "Orphan.olean.private"), "orphan private part");
    File.WriteAllText(Path.Combine(root, "Proof.trace"), "not a module part");
    SortedDictionary<string, string> Snapshot() =>
        ConsumerArtifactSnapshot(root);
    string Manifest(SortedDictionary<string, string> snapshot) =>
        JsonSerializer.Serialize(ConsumerSnapshotParts(snapshot, "Proof.olean", path));
    var snapshot = Snapshot();
    var manifest = Manifest(snapshot);
    if (manifest != JsonSerializer.Serialize(ConsumerModuleParts(path)))
        throw new Exception("Snapshot changed the exact replay manifest bytes.");
    if (snapshot.Count != 5 || !snapshot.ContainsKey("Orphan.olean.private") ||
        !snapshot.ContainsKey("Proof.olean.unexpected"))
        throw new Exception("Discovery lost orphan or unknown artifact parts.");
    foreach (var suffix in new[] { "", ".private", ".server" })
    {
        var before = File.ReadAllText(path + suffix);
        File.WriteAllText(path + suffix, "tampered " + suffix);
        if (Manifest(Snapshot()) == manifest)
            throw new Exception("Fresh snapshot missed changed module part: " + suffix);
        File.WriteAllText(path + suffix, before);
        File.Delete(path + suffix);
        if (Manifest(Snapshot()) == manifest)
            throw new Exception("Fresh snapshot missed removed module part: " + suffix);
        File.WriteAllText(path + suffix, before);
    }
    File.WriteAllText(Path.Combine(root, "Shadow.olean"), "new module");
    if (!Snapshot().ContainsKey("Shadow.olean")) throw new Exception("Fresh snapshot missed an added module.");
    // Windows resolves part names without regard to casing, including existing package artifacts.
    if (OperatingSystem.IsWindows())
    {
        File.Move(path + ".private", path + ".PRIVATE");
        if (Manifest(Snapshot()) != JsonSerializer.Serialize(ConsumerModuleParts(path)))
            throw new Exception("Snapshot changed case-insensitive part resolution.");
    }
    Console.WriteLine("PASS consumer snapshots preserve manifests and detect changed, removed and added artifacts");

    // Reduced from Lake traces for the same Extracted.lean across two consumer cache generations.
    var stem = Path.Combine(root, "Extracted");
    var trace = stem + ".trace";
    ExtractionBuildState Capture(string deps, string transitive, string direct)
    {
        File.WriteAllText(trace, $$"""
            {"schemaVersion":"2025-09-10","log":[{"message":"unrelated output"}],
             "inputs":[["deps",[["leancil_generated/Extracted:extraDep",[]],["imports",[
               ["CIL.Runtime.ProgramEntry transitive imports (legacy)","{{transitive}}"],
               ["CIL.Runtime.ProgramEntry:importAllArts","{{direct}}"]]]]]],
             "depHash":"{{deps}}"}
            """);
        var state = ExtractionBuildState.Capture(stem);
        if (!state.Description.Contains("trace sha256=" + Sha(trace), StringComparison.Ordinal))
            throw new Exception("Lake provenance and trace hash disagree.");
        return state;
    }
    var original = Capture("2e6a7433a94da6e9", "7f9d12a6f342792a", "84546025f903bcdc");
    var rebuilt = Capture("6cbbdc82873b7e25", "8a24ec70e7aec557", "9ecbc2f36edf1172");
    var change = original.CompareInputs(rebuilt);
    if (change != "Lake depHash before=2e6a7433a94da6e9, after=6cbbdc82873b7e25, " +
        "first changed import \"CIL.Runtime.ProgramEntry:importAllArts\" " +
        "before=84546025f903bcdc, after=9ecbc2f36edf1172")
        throw new Exception("Missing direct Lake import change: " + change);
    var earlier = Capture("1f6647cdf3457099", "92551c50928ed3a1", "9ecbc2f36edf1172");
    var later = Capture("984b899d367d6899", "9c7c873cad11dfde", "9ecbc2f36edf1172");
    if (!earlier.CompareInputs(later).Contains("transitive imports (legacy)", StringComparison.Ordinal) ||
        !later.CompareInputs(later).Contains("import hashes unchanged", StringComparison.Ordinal))
        throw new Exception("Confused an unchanged import with a changed transitive closure.");
    string?[] unreadable = [null, "{", """{"inputs":42,"depHash":null}""",
        """{"inputs":[],"depHash":"\uD800"}""", new string('x', 1024 * 1024 + 1)];
    foreach (var content in unreadable)
    {
        if (content is null) File.Delete(trace);
        else File.WriteAllText(trace, content);
        var missing = original.CompareInputs(ExtractionBuildState.Capture(stem));
        if (!missing.Contains("import hashes unavailable", StringComparison.Ordinal))
            throw new Exception("An unreadable Lake trace was treated as evidence of an import change.");
    }
    Console.WriteLine("PASS extraction provenance distinguishes direct, transitive and unavailable import hashes");
}
finally { Directory.Delete(root, true); }
