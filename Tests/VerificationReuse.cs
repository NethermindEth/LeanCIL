#!/usr/bin/env dotnet
#:property PublishAot=false
#:include ../scripts/Verification/Verification.cs
#:include ../scripts/Checking/DeepChecks.cs
#:include ../scripts/Checking/FailureReports.cs
#:include ../scripts/Checking/LeanDiagnostics.cs
#:include ../scripts/Checking/BindingImage.cs
#:include ../scripts/Checking/DeepCheckInputs.cs

using System.Diagnostics;

var output = At("artifacts/VerificationReuse");
Directory.CreateDirectory(output);
var proof = Path.Combine(output, "Contract.lean");
// The support import makes a new session exercise certified dependency reuse, not only proof reuse.
var addProof = File.ReadAllText(At("Examples/Proofs/Add.lean"));
var baseline = "import Tests.Support\n" + addProof;
File.WriteAllText(proof, baseline);
var assembly = At("Examples/Assembly/bin/Examples.dll");
const string entry = "Arithmetic::Add(ulong,ulong)";
// Verify against a supplied certified library, as CI does, under a cache of this run's own: the
// reuse checks must count only certifications this run made, never ones a previous run left.
var isolatedCache = At("artifacts/VerificationReuseCache");
if (Directory.Exists(isolatedCache)) DeleteTree(isolatedCache);
if (string.IsNullOrWhiteSpace(Environment.GetEnvironmentVariable("LEANCIL_CERTIFIED_LIBRARY")))
{
    var certifiedBase = At("artifacts/VerificationReuseLibrary");
    if (Directory.Exists(certifiedBase)) DeleteTree(certifiedBase);
    using var producer = new Program();
    Environment.SetEnvironmentVariable("LEANCIL_CERTIFIED_LIBRARY_SHA256", producer.PrepareLibrary(certifiedBase));
    Environment.SetEnvironmentVariable("LEANCIL_CERTIFIED_LIBRARY", certifiedBase);
}
Environment.SetEnvironmentVariable("LEANCIL_CACHE_DIR", isolatedCache);
CheckToolchainQueries();
using var verifier = new Program();
var timer = Stopwatch.StartNew();
verifier.Verify(assembly, "Examples", entry, proof, output);
var first = timer.ElapsedMilliseconds;
timer.Restart();
verifier.Verify(assembly, "Examples", entry, proof, output);
var repeated = timer.ElapsedMilliseconds;
if (verifier.extractionCacheHits == 0 || verifier.proofCacheHits == 0)
    throw new Exception("Repeated verification did not reuse certified artifacts");
verifier.Verify(assembly, "Examples", entry, proof, output, check: true);
var proofHits = verifier.proofCacheHits;
File.WriteAllText(proof, baseline + "\n-- A changed proof must be checked again.\n");
verifier.Verify(assembly, "Examples", entry, proof, output);
if (verifier.proofCacheHits != proofHits) throw new Exception("Changed proof reused old certification");
// The authenticated library already certifies its modules, so importing one starts no dependency query or build.
var importTrace = At("artifacts/VerificationReuseImportTrace");
if (Directory.Exists(importTrace)) DeleteTree(importTrace);
var savedTrace = Environment.GetEnvironmentVariable("LEANCIL_TRACE_DIRECTORY");
(string Name, DateTime Start, DateTime End)[] TracedStages(string source)
{
    File.WriteAllText(proof, source);
    var trace = Path.Combine(importTrace, Guid.NewGuid().ToString("N"));
    Environment.SetEnvironmentVariable("LEANCIL_TRACE_DIRECTORY", trace);
    try
    {
        using var importer = new Program { freshProofs = true, viewsStatement = true };
        importer.Verify(assembly, "Examples", entry, proof, output);
    }
    finally { Environment.SetEnvironmentVariable("LEANCIL_TRACE_DIRECTORY", savedTrace); }
    return [.. Directory.EnumerateFiles(trace, "*.jsonl").SelectMany(File.ReadLines)
        .Select(line => System.Text.Json.JsonDocument.Parse(line).RootElement)
        .Select(stage => (Name: stage.GetProperty("stage").GetString()!,
            Start: stage.GetProperty("startedAtUtc").GetDateTime(),
            Seconds: stage.GetProperty("durationSeconds").GetDouble()))
        .Select(stage => (stage.Name, stage.Start, stage.Start.AddSeconds(stage.Seconds)))];
}
string[] DependencyStages((string Name, DateTime Start, DateTime End)[] stages) =>
    [.. stages.Select(stage => stage.Name).Where(name => name is "lean --deps" ||
        name.StartsWith("Building proof dependencies", StringComparison.Ordinal))];
var certifiedStages = TracedStages(addProof);
var supportStages = TracedStages(baseline);
if (DependencyStages(certifiedStages) is { Length: > 0 } redundant)
    throw new Exception("An import of a certified module was queried or built: " + string.Join(", ", redundant));
if (DependencyStages(supportStages) is not ["lean --deps", _])
    throw new Exception("A support import beside a certified one was not queried once and built");
Console.WriteLine("PASS only imports the certified library does not hold are queried and built");
// The display executes initializers of a support module, which could change a file while the audit reads it.
bool DisplayOverlaps((string Name, DateTime Start, DateTime End)[] stages)
{
    var display = stages.Single(stage => stage.Name.EndsWith("LeanCILStatement.lean", StringComparison.Ordinal));
    return stages.Any(stage => stage != display && stage.Start < display.End && display.Start < stage.End);
}
if (!DisplayOverlaps(certifiedStages))
    throw new Exception("The display of a proof without user code waited for the audit");
if (DisplayOverlaps(supportStages))
    throw new Exception("A support module's code could run beside replay or the audit");
Console.WriteLine("PASS the statement display runs beside no check when the proof imports a support module");
File.WriteAllText(proof, """
    import Extracted
    import Lean
    set_option debug.skipKernelTC true
    run_cmd Lean.Elab.Command.liftCoreM <| Lean.addDecl (.thmDecl {
      name := `ExampleProof.helper
      levelParams := []
      type := Lean.mkConst ``False
      value := Lean.mkConst ``True.intro
    })
    set_option debug.skipKernelTC false
    theorem ExampleProof.correctness : False := ExampleProof.helper
    """);
for (var attempt = 0; attempt < 2; attempt++)
{
    try
    {
        verifier.Verify(assembly, "Examples", entry, proof, output);
        throw new Exception("Unchecked theorem was accepted");
    }
    catch (InvalidOperationException error) when (error.Message.Contains("while replaying declaration")) { }
    if (File.Exists(Path.Combine(output, "verified.json"))) throw new Exception("Failed proof retained a successful report");
}
// A module planted in a certified library read in place is never certified, even after the
// library was certified in this session: building it writes into the library, which is rejected
// as changed, and a later session that finds it already built reports its kernel replay failure.
var plantedLibrary = Path.Combine(Path.GetTempPath(), "leancil-reuse-" + Guid.NewGuid().ToString("N"));
CopyTree(verifier.library!, plantedLibrary);
var suppliedLibrary = Environment.GetEnvironmentVariable("LEANCIL_CERTIFIED_LIBRARY");
var suppliedDigest = Environment.GetEnvironmentVariable("LEANCIL_CERTIFIED_LIBRARY_SHA256");
Environment.SetEnvironmentVariable("LEANCIL_CERTIFIED_LIBRARY", plantedLibrary);
Environment.SetEnvironmentVariable("LEANCIL_CERTIFIED_LIBRARY_SHA256", Sha(Path.Combine(plantedLibrary, "cache-manifest.json")));
try
{
    const string forgedProof =
        "import Extracted\nimport CIL.ReuseForged\ntheorem ExampleProof.correctness : False := ReuseForged.helper\n";
    using (var planted = new Program())
    {
        File.WriteAllText(proof, baseline);
        planted.Verify(assembly, "Examples", entry, proof, output);
        File.WriteAllText(Path.Combine(planted.library!, "CIL", "ReuseForged.lean"), """
            import Lean
            set_option debug.skipKernelTC true
            run_cmd Lean.Elab.Command.liftCoreM <| Lean.addDecl (.thmDecl {
              name := `ReuseForged.helper
              levelParams := []
              type := Lean.mkConst ``False
              value := Lean.mkConst ``True.intro
            })
            """);
        File.WriteAllText(proof, forgedProof);
        try
        {
            planted.Verify(assembly, "Examples", entry, proof, output);
            throw new Exception("Unchecked imported helper was accepted");
        }
        catch (InvalidOperationException error) when (error.Message.Contains("changed on disk during verification") &&
            error.Message.Contains("ReuseForged")) { }
        if (File.Exists(Path.Combine(output, "verified.json")))
            throw new Exception("Failed dependency retained a successful report");
    }
    // The library now holds the forged module's outputs, which its manifest does not record.
    using var reopened = new Program();
    var dependencyStage = "";
    try
    {
        reopened.Verify(assembly, "Examples", entry, proof, output, stage: value => dependencyStage = value);
        throw new Exception("Unchecked imported helper already built into the library was accepted");
    }
    catch (InvalidOperationException error) when (error.Message.Contains("while replaying declaration") &&
        error.Message.Contains("ReuseForged.helper") && dependencyStage == "kernel replay") { }
    if (File.Exists(Path.Combine(output, "verified.json"))) throw new Exception("Failed dependency retained a successful report");
}
finally
{
    Environment.SetEnvironmentVariable("LEANCIL_CERTIFIED_LIBRARY", suppliedLibrary);
    Environment.SetEnvironmentVariable("LEANCIL_CERTIFIED_LIBRARY_SHA256", suppliedDigest);
    Directory.Delete(plantedLibrary, true);
}
Console.WriteLine("PASS imported helper built into the library is rejected, and replayed once it is there");
File.WriteAllText(proof, baseline);
using var second = new Program();
timer.Restart();
second.Verify(assembly, "Examples", entry, proof, output);
var newSession = timer.ElapsedMilliseconds;
if (second.extractionCacheHits == 0 || second.proofCacheHits == 0 || second.supportCacheHits == 0)
    throw new Exception("New verifier session did not reuse certified dependencies and proofs");
using var freshProof = new Program { freshProofs = true };
freshProof.Verify(assembly, "Examples", entry, proof, output);
if (freshProof.extractionCacheHits != 0 || freshProof.proofCacheHits != 0 || freshProof.supportCacheHits != 0 ||
    freshProof.libraryKey != second.libraryKey || freshProof.libraryBuild != second.libraryBuild)
    throw new Exception("Fresh proof reused proof/support artifacts or bypassed the existing certified library");
Console.WriteLine("PASS fresh proof bypasses proof/support reuse while retaining the certified library");

// The session holds no compiled Extracted, so a support module importing it cannot be built, certified or
// cached; a support entry therefore never holds a module bound to one extraction.
{
    var supportOutput = At("artifacts/ExtractedSupport");
    Directory.CreateDirectory(supportOutput);
    var supportProof = Path.Combine(supportOutput, "Proof.lean");
    File.WriteAllText(supportProof, "import Tests.ExtractedSupport\n" + addProof);
    var lakefilePath = At("lakefile.toml");
    var lakefileBytes = File.ReadAllBytes(lakefilePath);
    var supportModule = At("Tests/ExtractedSupport.lean");
    try
    {
        // Registered only while this check runs: a library that imports Extracted fails every full library build.
        File.AppendAllText(lakefilePath, "\n[[lean_lib]]\nname = \"Tests.ExtractedSupport\"\n");
        File.WriteAllText(supportModule,
            "import Extracted\n\ntheorem ExtractedSupport.program : True := True.intro\n");
        using var importing = new Program();
        try
        {
            importing.Verify(assembly, "Examples", entry, supportProof, supportOutput);
            throw new Exception("A support module importing Extracted was built and its proof reported verified");
        }
        catch (InvalidOperationException error) when (error.Message.Contains("unknown module prefix 'Extracted'")) { }
        if (importing.supportCacheHits != 0 || File.Exists(Path.Combine(supportOutput, "verified.json")))
            throw new Exception("A support module importing Extracted was restored or left a successful report");
    }
    finally
    {
        File.WriteAllBytes(lakefilePath, lakefileBytes);
        if (File.Exists(supportModule)) File.Delete(supportModule);
    }
    Console.WriteLine("PASS a support module importing Extracted cannot be built or cached");
}
// A toolchain query started early answers only for the release it was started under. Its failure reaches the reader,
// and disposal waits for it even when nothing read it.
static void CheckToolchainQueries()
{
    var release = At("lean-toolchain");
    var releaseBytes = File.ReadAllBytes(release);
    var traces = At("artifacts/VerificationReuseQueries");
    if (Directory.Exists(traces)) DeleteTree(traces);
    var saved = new[] { "LEANCIL_TRACE_DIRECTORY", "PATH" }
        .ToDictionary(name => name, Environment.GetEnvironmentVariable);
    int Queries(Action<Program> use, string? resolved = null)
    {
        var trace = Path.Combine(traces, Guid.NewGuid().ToString("N"));
        Directory.CreateDirectory(trace);
        Environment.SetEnvironmentVariable("LEANCIL_TRACE_DIRECTORY", trace);
        using (var early = new Program { resolvedToolchain = resolved })
        {
            early.StartToolchainQuery();
            use(early);
        }
        return Directory.EnumerateFiles(trace, "*.jsonl").SelectMany(File.ReadLines).Count();
    }
    try
    {
        var expected = QueryToolchain();
        void RequirePrefix(Program program)
        {
            if (program.Toolchain != expected || program.Toolchain != expected)
                throw new Exception("An early toolchain query changed the toolchain");
        }
        if (Queries(RequirePrefix) != 1) throw new Exception("An early toolchain query was repeated or not used");
        if (Queries(_ => { }) != 1) throw new Exception("Disposal left a toolchain query running");
        if (Queries(RequirePrefix, expected) != 0) throw new Exception("A known toolchain was queried again");
        var changed = Queries(program =>
        {
            File.AppendAllText(release, "\n");
            // An unhandled failure would end the process before a finally block restored the checkout's file.
            var read = Task.Run(() => program.Toolchain);
            Task.WaitAny(read);
            File.WriteAllBytes(release, releaseBytes);
            if (read.GetAwaiter().GetResult() != expected)
                throw new Exception("Another spelling of the release changed the toolchain");
        });
        if (changed != 2) throw new Exception("The answer for an earlier release was used after the release changed");
        Environment.SetEnvironmentVariable("PATH", "");
        Queries(_ => { });
        Queries(program =>
        {
            const string missing = "Required command not found: lean";
            string? reported = null;
            try { _ = program.Toolchain; }
            catch (InvalidOperationException error) { reported = error.Message; }
            if (reported != missing) throw new Exception("The failure of an early toolchain query was not reported");
            Environment.SetEnvironmentVariable("PATH", saved["PATH"]);
            RequirePrefix(program);
        });
    }
    finally
    {
        foreach (var (name, value) in saved) Environment.SetEnvironmentVariable(name, value);
    }
    Console.WriteLine("PASS an early toolchain query is bound to its release, reports its failure and is waited for");
}
Console.WriteLine($"PASS certified reuse, proof-edit invalidation, repeated unchecked-theorem rejection and new-session reuse; first={first}ms repeat={repeated}ms new-session={newSession}ms");
