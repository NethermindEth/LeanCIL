#!/usr/bin/env dotnet
#:property PublishAot=false
#:include ProofCost/ProofCostReport.cs
#:include Checking/CertificateCases.cs
#:include Verification/Verification.cs
#:include Checking/DeepChecks.cs
#:include Checking/FailureReports.cs
#:include Checking/LeanDiagnostics.cs
#:include Checking/BindingImage.cs
#:include Checking/DeepCheckInputs.cs
#:include CI/CertifiedLibraryDonor.cs
#:include CI/ExportVerificationSuites.cs
#:include CI/VerificationGroupRunner.cs
#:include CI/VerificationSuites.cs

using System.Text.Json;
using static ProofCostReport;

static void Require(bool condition, string claim)
{
    if (!condition) throw new InvalidOperationException("Proof cost regression failed: " + claim);
    Console.WriteLine("PASS " + claim);
}

static string Source([System.Runtime.CompilerServices.CallerFilePath] string path = "") => path;

static Row Proof(string name, long heartbeats, long elapsedMs = 100, string group = "Tests.Sample") =>
    new(group, name, "theorem", new(StringComparer.Ordinal) { ["heartbeats"] = heartbeats, ["elapsedMs"] = elapsedMs });

static Row Module(long heartbeats, long oleanBytes, string group = "Tests.Sample") =>
    new(group, ModuleRow, ModuleKind,
        new(StringComparer.Ordinal) { ["heartbeats"] = heartbeats, ["oleanBytes"] = oleanBytes });

static Measurement Tree(string label, params Row[] rows) => new(Schema, label, [.. rows], []);

static Comparison Against(Row before, Row after, params Accepted[] accepted) =>
    Compare(Tree("base", before), Tree("head", after), accepted);

// Importers must share the task even while its compiled file is being written.
var moduleTasks = new ModuleTasks();
var started = new TaskCompletionSource(TaskCreationOptions.RunContinuationsAsynchronously);
var completed = new TaskCompletionSource<string?>(TaskCreationOptions.RunContinuationsAsynchronously);
var measurements = 0;
Task<string?> SharedMeasurement(string _)
{
    Interlocked.Increment(ref measurements);
    started.TrySetResult();
    return completed.Task;
}
var importers = Enumerable.Range(0, 128).Select(_ =>
    Task.Run(() => moduleTasks.Get("Shared", SharedMeasurement))).ToArray();
await started.Task;
Require(importers.All(task => !task.IsCompleted), "importers wait for the whole shared measurement");
completed.SetResult("measurement failed");
await Task.WhenAll(importers);
Require(measurements == 1 && importers.All(task => task.Result == "measurement failed"),
    "parallel importers measure a shared module once and retain its failure");
Require(await moduleTasks.Get("Shared", SharedMeasurement) == "measurement failed" && measurements == 1,
    "subsequent imports reuse the completed measurement");

// A long import chain uses queued tasks rather than one native stack frame per module.
foreach (var depth in new[] { 1_000, 10_000 })
{
    var imports = new ModuleImports();
    var reads = 0;
    string[] ReadImports(string name)
    {
        reads++;
        var index = int.Parse(name, System.Globalization.CultureInfo.InvariantCulture);
        return index == depth ? [] : [(index + 1).ToString(System.Globalization.CultureInfo.InvariantCulture)];
    }
    Require(imports.Resolve("0", ReadImports).Failure is null && reads == depth + 1 &&
        imports.Resolve("1", ReadImports).Failure is null && reads == depth + 1,
        $"a chain of {depth} imports is checked once without recursive traversal");
    var chain = new ModuleTasks();
    var visited = 0;
    Task<string?> Visit(string name)
    {
        Interlocked.Increment(ref visited);
        var index = int.Parse(name, System.Globalization.CultureInfo.InvariantCulture);
        return index == depth ? Task.FromResult<string?>(null)
            : chain.Get((index + 1).ToString(System.Globalization.CultureInfo.InvariantCulture), Visit);
    }
    Require(await chain.Get("0", Visit) is null && visited == depth + 1,
        $"a chain of {depth} imports measures each module once without recursive scheduling");
}

var cycle = new ModuleImports();
Require(cycle.Resolve("Left", name => name == "Left" ? ["Right"] : ["Left"]).Failure is not null,
    "cyclic imports fail before their measurements can wait for each other");
var diamond = new ModuleImports();
var diamondReads = 0;
Require(diamond.Resolve("Root", name =>
{
    diamondReads++;
    return name switch { "Root" => ["Left", "Right"], "Left" or "Right" => ["Shared"], _ => [] };
}).Failure is null && diamondReads == 4, "a shared import is read once in a diamond");

// A proof that costs more than the threshold and the floor allow is what the check exists to stop.
var inflated = Against(Proof("slow", 10_000_000), Proof("slow", 12_000_000));
Require(inflated.Failed && inflated.Regressions.Single() is { Name: "slow", Measure: "heartbeats" },
    "a proof whose heartbeats grow by 20% fails");
var report = Markdown(inflated);
Require(report.Contains("**Failed:** 1 regressions") && report.Contains("| 10,000,000 | 12,000,000 | +20.0% |") &&
    report.Contains("\"from\": 10000000") && report.Contains("\"to\": 12000000"),
    "the summary names the regression and the entry that would accept it");

// Each fixture writes to a private run directory. Only that directory's suffix varies between runs.
const string cache = "SupportExtractionCache";
const string union = "ConsumerSupportUnion";
const string reuse = "CertificateReuse";
const string firstRun = "-917db7d109244f9fb780a23a436f105c";
const string nextRun = "-82bf6b2e06dd4dccb2b7d9cebc77665f";
const string proofPath = "/Extraction/Proof";
var cacheBefore = Proof("cost", 1_000_000, group: cache + firstRun + proofPath);
var cacheAfter = Proof("cost", 2_000_000, group: cache + nextRun + proofPath);
var increased = Against(cacheBefore, cacheAfter);
Require(increased.Failed && increased.Regressions.Single().Group == cache + proofPath &&
    !Markdown(increased).Contains("have no rows at the base") && cacheBefore.Group == cache + firstRun + proofPath,
    "different run identifiers cannot hide increased proof cost or change the original receipt");
Require(!Against(cacheBefore, cacheAfter,
    new Accepted(cache + proofPath, "cost", "heartbeats", 1_000_000, 2_000_000, "extra work")).Failed,
    "a reviewed increase uses the stable proof name");

const string otherProof = "/OtherExtraction/Proof";
var reused = Against(Module(100_000, 90_000, reuse + "-1234abcd" + otherProof),
    Module(100_000, 130_000, reuse + "-4867e61f" + otherProof));
Require(reused.Regressions.Single() is { Group: reuse + otherProof, Measure: "oleanBytes" },
    "certificate reuse module sizes compare across short run identifiers");
const string helper = "/Extraction0/Client.Indirect";
const string sibling = "/Extraction1/Client.Indirect";
var paired = Compare(
    Tree("base", Proof("read", 100_000, group: union + firstRun + helper),
        Proof("read", 200_000, group: union + firstRun + sibling)),
    Tree("head", Proof("read", 200_000, group: union + nextRun + sibling),
        Proof("read", 100_000, group: union + nextRun + helper)), []);
Require(!paired.Failed && paired.Changes.Count(change => change.Measure == "heartbeats") == 2 &&
    paired.Changes.All(change => change.Status == Status.Unchanged),
    "consumer helper modules stay distinct across extractions in either order");
var missingProof = Compare(Tree("base", cacheBefore),
    Tree("head", Proof("kept", 1)) with
    {
        Unmeasured = [new(cache + nextRun + proofPath, "proof changed")]
    }, []);
Require(missingProof.Failed && missingProof.Failures.Single().Contains(cache + proofPath),
    "a changed run identifier cannot hide a proof that stopped being measurable");
foreach (var (original, nextOutput) in new[]
{
    (cache + firstRun + "/Extraction", cache + nextRun + "/Extraction"),
    (reuse + "-1234abcd", reuse + "-4867e61f")
})
{
    var refused = Tree("head", Proof("kept", 1)) with { Unmeasured = [new(nextOutput, "refused certificate")] };
    var outputLost = Compare(Tree("base", Module(1, 10, original + "/Extracted")), refused, []);
    Require(outputLost.Failures.Single().Contains("refused certificate"),
        "a refused certificate loses the original output across runs of " + original);
    Require(!Compare(Tree("base", Module(1, 10, original + "/Nested/Extracted")), refused, []).Failed,
        "an output's certificate does not cover nested outputs");
}
var ambiguous = Compare(Tree("base", cacheBefore),
    Tree("head", cacheAfter, Proof("different", 10, group: cache + firstRun + proofPath)), []);
Require(ambiguous.Failures.Any(error => error.Contains("head") && error.Contains(cache)),
    "distinct runs in one measurement cannot supply different rows of one fixture");
Require(Compare(Tree("base", cacheBefore, Proof("different", 10, group: cache + proofPath)),
    Tree("head", cacheAfter), []).Failures.Any(error => error.Contains("base") && error.Contains(cache)),
    "a stable directory and a suffixed directory cannot both claim a fixture at the base");
var mixedRuns = Tree("head", cacheAfter) with { Unmeasured = [new(cache + firstRun + "/Other", "missing")] };
Require(Compare(Tree("base", cacheBefore), mixedRuns, []).Failures.Single().Contains("multiple runs"),
    "a second run with only unmeasured groups still makes the comparison ambiguous");
foreach (var path in new[] { "Other" + firstRun, "Nested/" + cache + firstRun, cache + "-1234abcd",
    reuse + firstRun, reuse + "-1234abcg", reuse + "-1234ABCD", "Add-1234abcd", union + firstRun + "-copy" })
{
    var unchanged = Against(Proof("name", 1, group: path + proofPath), Proof("name", 1, group: path + proofPath));
    Require(unchanged.Changes.Count > 0 && unchanged.Changes.All(change => change.Group == path + proofPath),
        "preserve " + path);
}

// Reruns of one tree differ by a few heartbeats; an unchanged proof must never fail on that.
Require(!Against(Proof("same", 75_275_020), Proof("same", 75_275_026)).Failed,
    "run-to-run heartbeat jitter passes");
Require(!Against(Proof("small", 20_000), Proof("small", 60_000)).Failed,
    "a small proof that triples below the absolute floor passes");
Require(!Against(Proof("large", 100_000_000), Proof("large", 104_000_000)).Failed,
    "a large proof that grows by less than the threshold passes");
Require(Against(Proof("large", 100_000_000), Proof("large", 106_000_000)).Failed,
    "a large proof that grows by more than the threshold fails");
Require(!Against(Proof("faster", 12_000_000), Proof("faster", 10_000_000)).Failed, "a cheaper proof passes");

// Elapsed time depends on the runner's load, so it is reported and can never decide the result.
Require(!Against(Proof("timed", 1_000_000, elapsedMs: 100), Proof("timed", 1_000_000, elapsedMs: 100_000)).Failed,
    "elapsed time never fails the comparison");

// Shorter source that builds larger terms shows up as compiled size.
var larger = Against(Module(1_000_000, 1_000_000), Module(1_000_000, 1_200_000));
Require(larger.Regressions.Single().Measure == "oleanBytes", "a module whose olean grows by 20% fails");

// An accepted increase is a reviewed entry for its own values, so it cannot excuse a later regression.
var entry = new Accepted("Tests.Sample", "slow", "heartbeats", 10_000_000, 12_000_000, "stronger statement");
var accepted = Against(Proof("slow", 10_000_000), Proof("slow", 12_000_000), entry);
Require(!accepted.Failed && accepted.UnusedAccepted.Count == 0 &&
    accepted.Changes.Single(change => change.Measure == "heartbeats").Status == Status.Accepted,
    "an accepted increase passes");
// The rerun that checks an accepted entry measures a few heartbeats off the run that printed it.
Require(!Against(Proof("slow", 10_000_006), Proof("slow", 12_000_019), entry).Failed,
    "an accepted increase still passes when a rerun jitters");
Require(Against(Proof("slow", 10_000_000), Proof("slow", 13_000_000), entry).Failed,
    "growth beyond the accepted value still fails");
var stale = Against(Proof("slow", 12_000_000), Proof("slow", 14_000_000), entry);
Require(stale.Failed && stale.UnusedAccepted.Single() == entry,
    "an entry accepted against an older base does not excuse new growth");
var unrelated = Against(Proof("other", 1_000_000), Proof("other", 1_000_000), entry);
Require(!unrelated.Failed && Markdown(unrelated).Contains("matched nothing"),
    "a stale entry is reported and does not fail an unrelated change");

// A new or renamed proof has no base, and its module grows because of it; neither is a regression.
var grown = Compare(Tree("base", Proof("old", 9_000_000), Module(9_000_000, 100_000)),
    Tree("head", Proof("old", 9_000_000), Proof("added", 9_000_000), Module(18_000_000, 200_000)), []);
Require(!grown.Failed && grown.Changes.Any(change => change.Status == Status.Added),
    "a module that gained a proof is not blamed for that proof's cost");
var renamed = Compare(Tree("base", Proof("old", 9_000_000), Module(9_000_000, 100_000)),
    Tree("head", Proof("renamed", 9_000_000), Module(9_000_000, 100_000)), []);
Require(!renamed.Failed && renamed.Changes.Any(change => change.Status == Status.Removed),
    "added and removed rows are reported only");
// With the same proofs on both sides, a module that grows did so because its proofs cost more.
var heavier = Compare(Tree("base", Proof("old", 40_000), Module(9_000_000, 100_000)),
    Tree("head", Proof("old", 45_000), Module(18_000_000, 100_000)), []);
Require(heavier.Regressions.Single() is { Name: ModuleRow, Measure: "heartbeats" },
    "a module with the same proofs that costs more fails");

// A proof that stops being measurable would otherwise leave the table without anyone noticing.
var lost = Compare(Tree("base", Proof("gone", 1_000_000), Proof("kept", 1, group: "Tests.Other")),
    new Measurement(Schema, "head", [Proof("kept", 1, group: "Tests.Other")],
        [new Unmeasured("Tests.Sample", "unknown module")]), []);
Require(lost.Failed && lost.Failures.Single().Contains("unknown module"),
    "a proof measured at the base but not at the head fails");
Measurement Partial(string label) => new(Schema, label, [Proof("kept", 1)], [new Unmeasured("Lost", "reason")]);
var neverMeasured = Compare(Partial("base"), Partial("head"), []);
Require(!neverMeasured.Failed && Markdown(neverMeasured).Contains("Not measured at the head"),
    "a proof neither side can measure is listed without failing");
Require(Compare(Tree("base", Proof("twice", 1), Proof("twice", 2)), Tree("head", Proof("twice", 1)), [])
        .Failed,
    "a measurement that repeats a row fails");
Require(Compare(Tree("base"), Tree("head"), []).Failed, "a head with nothing measured fails");
// A suite the base lacks leaves nothing to compare, which must not read as a pass.
var baseless = Compare(Tree("base"), Tree("head", Proof("new", 9_000_000)), []);
Require(!baseless.Failed && Markdown(baseless).Contains("**Not compared:**") &&
    !Markdown(baseless).Contains("**Passed:**"), "a base with nothing measured is reported as not compared");
// A regression in a shared tactic reaches thousands of rows; the job summary has a size limit.
var many = Compare(Tree("base", [.. Enumerable.Range(0, 500).Select(index => Proof($"proof{index}", 1_000_000))]),
    Tree("head", [.. Enumerable.Range(0, 500).Select(index => Proof($"proof{index}", 2_000_000))]), []);
Require(many.Regressions.Count() == 500 && Markdown(many).Contains("The largest 100 are listed") &&
    Markdown(many).Length < 200_000, "a summary of many regressions stays bounded");

// Other producers add rows with their own measures; they are carried and reported and never decide.
static Row Fixture(long milliseconds) => new("stepping-scaling", "64 instructions", "fixture",
    new(StringComparer.Ordinal) { ["msPerInstruction"] = milliseconds, ["proofBytesPerInstruction"] = 4_096 });
var fixture = Compare(Tree("base", Fixture(10)), Tree("head", Fixture(1_000)), []);
Require(!fixture.Failed && Markdown(fixture).Contains("| msPerInstruction | 10 | 1,000 |"),
    "rows with measures this tool does not know are reported only");

var directory = Path.Combine(Path.GetTempPath(), "leancil-proof-cost-" + Guid.NewGuid().ToString("N"));
Directory.CreateDirectory(directory);
try
{
    string Save(string name, Measurement measurement)
    {
        var path = Path.Combine(directory, name);
        File.WriteAllText(path, JsonSerializer.Serialize(measurement, ProofCostReport.Json));
        return path;
    }
    var first = Save("base.json", Tree("base", Proof("slow", 10_000_000)));
    var fixtures = Save("fixtures.json", Tree("base", Fixture(10)));
    var second = Save("head.json", Tree("head", Proof("slow", 12_000_000)));
    var merged = Read([first, fixtures]);
    Require(merged.Rows.Count == 2 && merged.Rows[1].Measures["msPerInstruction"] == 10,
        "measurements from several producers merge into one");
    var markdown = Path.Combine(directory, "report.md");
    Require(ProofCostReport.Run(["compare", "--base", first, "--head", second, "--markdown", markdown]) == 1 &&
        File.ReadAllText(markdown).Contains("### Regressions"), "the command exits nonzero on a regression");
    var acceptedPath = Path.Combine(directory, "accepted.json");
    File.WriteAllText(acceptedPath, JsonSerializer.Serialize(new[] { entry }, ProofCostReport.Json));
    Require(ProofCostReport.Run(["compare", "--base", first, "--head", second, "--accepted", acceptedPath]) == 0,
        "the command exits zero once the increase is accepted");
    Require(ProofCostReport.Run(["compare", "--base", first, "--head", first]) == 0, "an unchanged tree exits zero");
}
finally { Directory.Delete(directory, true); }

// Only the tables that just name a library are test libraries; the shipped and editor libraries are not.
var libraries = TestLibraries("""
    name = "leancil"

    [[lean_lib]]
    name = "CIL"
    globs = ["CIL", "CIL.Observe"]

    # Editor-only modules.
    [[lean_lib]]
    name = "LeanCILEditor"
    srcDir = ".lake/leancil"

    [[lean_lib]]
    name = "Tests.Automation"

    [[lean_exe]]
    name = "leancil-audit"

    [[lean_lib]]
    # A comment does not make the table more than a name.
    name = "Tests.CodeAt"
    """.Replace("\n    ", "\n").Trim());
Require(libraries is ["Tests.Automation", "Tests.CodeAt"], "test libraries are the tables that only name a library");

Require(Imports("""
    /- A header comment
       over two lines. -/
    import CIL.Safety -- trailing comment
    public import Tests.Support.Frames
    import all Extracted

    -- A comment between imports.
    import ExtractedSymbols
    open CIL
    import NotAnImport
    """) is ["CIL.Safety", "Tests.Support.Frames", "Extracted", "ExtractedSymbols"],
    "imports are read up to the first command");

using var commands = JsonDocument.Parse("""
    {"module":"Tests.Sample","commands":[
      {"label":"example","kind":"example","heartbeats":10,"sourceLines":2,"elapsedMs":1},
      {"label":"example","kind":"example","heartbeats":20,"sourceLines":3,"elapsedMs":1},
      {"label":"Tests.Sample.holds","kind":"theorem","heartbeats":30,"kernelHeartbeats":5,"sourceLines":4}]}
    """);
var rows = Rows("Tests.Sample", commands.RootElement, oleanBytes: 512, sourceLines: 12);
Require(rows.Select(row => row.Name).SequenceEqual(["example", "example #2", "Tests.Sample.holds", ModuleRow]) &&
    rows[^1] is { Kind: ModuleKind } total && total.Measures["heartbeats"] == 60 &&
    total.Measures["oleanBytes"] == 512 && total.Measures["sourceLines"] == 12 &&
    total.Measures["kernelHeartbeats"] == 5,
    "repeated labels stay distinct and the module row totals its commands");

// Measuring costs a second verification of each suite, so only what the change can affect is measured.
const string selection = """
    {"include":[{"suite":"core","suites":["core"],"timeout":30},
      {"suite":"outlines-components","suites":["outlines-components"],"timeout":30},
      {"suite":"docs+cli","suites":["docs","cli"],"timeout":30}]}
    """;
Require(Sources(selection, ["Tests/Loops.cs"]) is [],
    "a C# test-harness edit that touches no library, extractor or Lean proof skips redundant proof-cost re-elaboration");
Require(Sources(selection, ["Examples/Proofs/Add.lean"]) is ["core", "outlines-components"] &&
    Sources(selection, ["Extractor/LeanEmitter.cs"]) is ["core", "outlines-components"],
    "an example proof or extractor change measures selected proof suites without re-measuring all test libraries");
Require(Sources(selection, ["CIL/Safety/Stepping.lean"]) is [LibrariesSource, "core", "outlines-components"] &&
    Sources(selection, ["lakefile.toml"]) is [LibrariesSource, ..],
    "a CIL library or build change measures both the test libraries and selected proof suites");
Require(Sources("""{"include":[{"suite":"docs","suites":["docs"],"timeout":30}]}""", ["docs/CI.md"]) is [],
    "a documentation change measures nothing");

// Main measures each source once. A pull request takes those rows as its base only when the file has
// the digest main's job logged and the same measurer wrote it for that commit; it never measures a base.
var scratch = Directory.CreateTempSubdirectory("proof-cost-test").FullName;
string RowsFile(string directory, string source, params Row[] rows)
{
    Directory.CreateDirectory(Path.Combine(scratch, directory));
    var path = Path.Combine(scratch, directory, source + ".json");
    File.WriteAllText(path, JsonSerializer.Serialize(Tree(source, rows), ProofCostReport.Json));
    return Path.Combine(scratch, directory);
}
RowsFile("measured", "core", Proof("slow", 10_000_000));
RowsFile("measured", "outlines-components", Proof("read", 10_000_000));
RowsFile("measured", "loops");
var bundle = Path.Combine(scratch, "proof-cost-rows.json");
var published = Publish(Path.Combine(scratch, "measured"), "measurer", "base commit");
Require(published.Sources.Keys.SequenceEqual(["core", "outlines-components"]),
    "a source main measured without rows is not published as a base");
File.WriteAllText(bundle, JsonSerializer.Serialize(published, ProofCostReport.Json));
var digest = Convert.ToHexStringLower(System.Security.Cryptography.SHA256.HashData(File.ReadAllBytes(bundle)));
var baseRows = PublishedRows(bundle, digest, "measurer", "base commit");
Require(baseRows.Keys.Order().SequenceEqual(["core", "outlines-components"]) && baseRows["core"].Rows.Single().Name == "slow",
    "published rows are the base of the sources they hold");
Require(PublishedRows(null, null, "measurer", "base commit").Count == 0 &&
    PublishedRows(bundle, digest, "another measurer", "base commit").Count == 0 &&
    PublishedRows(bundle, digest, "measurer", "another commit").Count == 0,
    "no file, another measurer's rows and another commit's rows are no base");
var forged = false;
try { PublishedRows(bundle, digest[..63] + (digest[63] == '0' ? '1' : '0'), "measurer", "base commit"); }
catch (InvalidDataException) { forged = true; }
Require(forged, "rows without the digest their publisher logged are refused");

// Published rows are a base only for a run that measures its head the same way, down to the workflow
// steps that call the measurer; an edit elsewhere in the workflow keeps them.
var workflow = File.ReadAllText(Path.Combine(Path.GetDirectoryName(Source())!, "..", ".github", "workflows",
    "verification.yml")).ReplaceLineEndings("\n");
var suitesStep = WorkflowStep(workflow, MeasuringSteps[0]);
Require(MeasuringSteps.All(step => WorkflowStep(workflow, step).Contains("measure", StringComparison.Ordinal)) &&
    suitesStep.Contains("measure-suites", StringComparison.Ordinal) &&
    !suitesStep.Contains("--libraries", StringComparison.Ordinal),
    "each measuring step of the workflow is found, whole and alone");
Require(MeasurerKey(workflow) == MeasurerKey() &&
    MeasurerKey(workflow.Replace("measure-suites --tree .", "measure-suites --tree base")) != MeasurerKey(workflow) &&
    MeasurerKey(workflow.Replace("name: Build and verify", "name: Build, verify")) == MeasurerKey(workflow),
    "a change to a measuring step changes the measurer, and a change to another job does not");
// A suite's rows are the directories it declares, so a suite that shares a job is measured alone. The
// member running when a report was written must be its owner: anything else is a row that would be
// counted for the wrong suite, or for none, and stops the measurement.
Require(VerificationSuites.ProofOutputs.Keys.Order().SequenceEqual(VerificationSuites.ProofSuites.Order()),
    "every proof suite declares its output directories");
Require(Owner("ProofOutlines/core/Outlines/Choose") == "outlines" &&
    Owner("ConsumerSupportUnion-7c43a93156a9/Extraction0") == VerificationSuites.Packages &&
    Owner("AddModel") == "core" &&
    Owner("AddContract") == "core" && Owner("ConsumerBatchContract-7c43a93156a9") == VerificationSuites.Packages &&
    Owner("StructOutlines/Narrow") == "outlines-components" && Owner("CheckedConversions/conv_ovf_i1-32") is null &&
    Owner("Additional") is null, "an output belongs to the one suite that declares its directory");
var noon = new DateTime(2026, 11, 10, 12, 0, 0, DateTimeKind.Utc);
Require(Owner("CertificateReuse-56769cb9/OtherExtraction") == VerificationSuites.Packages &&
    Misattributed([new(VerificationSuites.Packages, noon, 0)],
        [("CertificateReuse-56769cb9/OtherExtraction", noon.AddSeconds(30))]).Count == 0,
    "certificate reuse outputs remain owned by the package suite so its proof cost is measured");
Require(Owner("ProofBindingFamilies/Equal32_scalar") == VerificationSuites.Packages &&
    Misattributed([new(VerificationSuites.Packages, noon, 0)],
        [("ProofBindingFamilies/Equal32_scalar", noon.AddSeconds(30))]).Count == 0,
    "certified binding families are included in package proof measurements");
Require(Owner("SummaryCalls-56769cb9") == VerificationSuites.Replay &&
    Owner("VerificationReuse") == VerificationSuites.Replay &&
    Owner("InitializedTypes") == VerificationSuites.Replay &&
    Owner("SupportExtractionCache-56769cb9") == VerificationSuites.Replay,
    "replay fixtures measure only their own proof outputs");
VerificationGroupRunner.SuiteRun[] members =
[
    new("conversions", noon, 0), new("outlines-components", noon.AddMinutes(1), 0),
    new("exportsprotected", noon.AddMinutes(2), 0)
];
Require(Misattributed(members,
    [
        ("CheckedConversions/conv_ovf_i1-32", noon.AddSeconds(30)), ("ReceiverLoopOutlines/Drain", noon.AddSeconds(90)),
        ("ContractExport-95758c4a/Package", noon.AddMinutes(3)),
        ("suite-caches/outlines-components/x", noon.AddSeconds(95))
    ]).Count == 0, "a grouped job whose members wrote only their own outputs is measured");
Require(Misattributed(members, [("ReceiverLoopOutlines/Drain", noon.AddMinutes(3))]).Single() is
    { Suite: "outlines-components", Problem: var twice } &&
    twice.Contains("belongs to outlines-components and was written while exportsprotected ran"),
    "an output of a proof suite that another member wrote is attributed to two suites and fails that suite");
Require(Misattributed(members, [("Undeclared/Drain", noon.AddSeconds(90))]).Single() is
    { Suite: "outlines-components", Problem: var undeclared } &&
    undeclared.Contains("verified by outlines-components, which does not declare it"),
    "an output a proof suite wrote outside its directories cannot be attributed and fails that suite");

// The job reports every source, including missing base rows and missing head measurements.
RowsFile("head", "core", Proof("slow", 12_000_000));
RowsFile("head", "loops", Proof("fresh", 9_000_000));
var reports = Report(["core", "loops", "libraries", "outlines-components"], baseRows, Path.Combine(scratch, "head"), [],
    DefaultThresholdPercent).ToDictionary(report => report.Source, report => report.Comparison);
Require(reports["core"] is { } core && core.Regressions.Single().Name == "slow" && Markdown(core, "core")
    .StartsWith("## Proof cost of core against the merge base", StringComparison.Ordinal),
    "each source is compared with its own base and titled by its name");
Require(reports["loops"] is null && reports["libraries"] is null,
    "a source main published no rows for is not compared, with or without head rows");
Require(reports["outlines-components"] is { Failed: true } unmeasured &&
    unmeasured.Failures.Contains("nothing was measured at the head"),
    "a source with a published base and no head rows fails");
Require(Report(["core", "loops"], PublishedRows(null, null, "measurer", "base commit"),
    Path.Combine(scratch, "head"), [], DefaultThresholdPercent).All(report => report.Comparison is null),
    "a merge base main published nothing for compares no source");

// Git's first parent is the base branch even when it is older than a merged side branch.
var historyDirectory = Directory.CreateDirectory(Path.Combine(scratch, "history")).FullName;
string Git(params string[] args)
{
    var result = Execute(["git", "-c", "user.name=Test", "-c", "user.email=test@example.invalid", .. args],
        historyDirectory);
    if (result.Code != 0) throw new InvalidOperationException(result.Output);
    return result.Output.Trim();
}
Git("init", "--quiet");
var emptyTree = Git("write-tree");
string Commit(string label, params string[] parents) =>
    Git(["commit-tree", emptyTree, "-m", label, .. parents.SelectMany(parent => new[] { "-p", parent })]);
var root = Commit("root");
var earlierMain = Commit("earlier main", root);
var side = Commit("main", earlierMain);
var nearest = Commit("nearest", root);
var merge = Commit("merge", nearest, side);
var candidates = ComparisonCommits(merge, historyDirectory, "main");
var stackBase = Commit("stack", merge);
var stacked = ComparisonCommits(stackBase, historyDirectory, "feature/parent");
Require(stacked[0] == stackBase && stacked[1] == merge && stacked[^1] == root &&
    stacked.Length == 6 && stacked.Contains(side) && stacked.Contains(nearest) &&
    Array.IndexOf(stacked, side) < Array.IndexOf(stacked, earlierMain),
    "a stack includes merged ancestors of its base before their parents");
foreach (var branch in new string?[] { null, "" })
    Require(ComparisonCommits(merge, historyDirectory, branch).SequenceEqual(candidates),
        "a run without a PR base branch follows first parents");
var tip = merge;
for (var index = 0; index <= MaximumAncestors; index++)
    tip = Commit("newer", tip);
var bounded = ComparisonCommits(tip, historyDirectory, "main");
Require(bounded.Length == MaximumAncestors + 1 && bounded[0] == tip && !bounded.Contains(merge),
    "a long history stops at the configured number of ancestors");
// Both parents extend beyond the checkout. The PR merge adds one generation above the base.
var mainTip = Commit("diverged main", root);
for (var index = 0; index < MaximumAncestors; index++)
    mainTip = Commit("main update", mainTip);
var wide = Commit("merge main into stack", tip, mainTip);
var change = Commit("proposed change", wide);
var prMerge = Commit("PR merge", wide, change);
Git("update-ref", "HEAD", prMerge);
var full = ComparisonCommits(wide, historyDirectory, "feature/parent");
// Mark both depth-12 boundaries in this scratch repository. The fixture needs no remote.
var boundaries = new[] { tip, mainTip }.Select(parent => Git("rev-parse", $"{parent}~{MaximumAncestors - 1}"));
File.WriteAllText(Path.Combine(historyDirectory, ".git", "shallow"), string.Join('\n', boundaries) + "\n");
var maximumCandidates = 2 * MaximumAncestors + 1;
var originalDirectory = Directory.GetCurrentDirectory();
string resolvedBase;
try
{
    Directory.SetCurrentDirectory(historyDirectory);
    resolvedBase = VerificationRuns.Revision("HEAD^1");
}
finally { Directory.SetCurrentDirectory(originalDirectory); }
Require(Git("rev-parse", "--is-shallow-repository") == "true" && resolvedBase == wide &&
    Git("rev-list", "--count", "HEAD^1") == maximumCandidates.ToString(),
    "the PR checkout sees only the base and ten generations on both sides");
var combined = ComparisonCommits(resolvedBase, historyDirectory, "feature/parent");
var firstParents = ComparisonCommits(resolvedBase, historyDirectory, "main");
Require(firstParents.Length == MaximumAncestors + 1 && !firstParents.Contains(mainTip) &&
    combined.Length == maximumCandidates && combined.Distinct().Count() == combined.Length &&
    combined[0] == wide && combined.Contains(mainTip) && firstParents.All(combined.Contains) &&
    !combined.Contains(change) && !combined.Contains(prMerge) &&
    combined.SequenceEqual(full),
    "both histories fit the checkout depth without duplicate lookups or PR head commits");
// Git makes loose objects read-only, which would prevent scratch cleanup on Windows.
if (OperatingSystem.IsWindows())
    foreach (var file in Directory.EnumerateFiles(historyDirectory, "*", SearchOption.AllDirectories))
        File.SetAttributes(file, FileAttributes.Normal);
Require(candidates.SequenceEqual([merge, nearest, root]), "a sibling push cannot donate proof cost rows");

(string Path, string Digest) Bundle(string commit, string measurer, params string[] sources)
{
    var file = Path.Combine(scratch, commit + ".json");
    var rows = new SortedDictionary<string, Measurement>(StringComparer.Ordinal);
    foreach (var source in sources) rows.Add(source, Tree(commit, Proof(source, 10_000_000)));
    var publication = new Published(Schema, measurer, commit, rows);
    File.WriteAllText(file, JsonSerializer.Serialize(publication, ProofCostReport.Json));
    return (file, Convert.ToHexStringLower(System.Security.Cryptography.SHA256.HashData(File.ReadAllBytes(file))));
}
var nearer = Bundle(nearest, "measurer", "core");
var older = Bundle(root, "measurer", "core", "libraries");
var mergedMain = Bundle(side, "measurer", "core");
var earlierRows = Bundle(earlierMain, "measurer", "core");
string StackBaseline((string Path, string Digest)? latest, (string Path, string Digest)? previous) =>
    NearestRows(["core"], stacked, "measurer", commit => commit == side ? latest :
        commit == earlierMain ? previous : commit == root ? older : null)["core"].Commit;
Require(StackBaseline(mergedMain, earlierRows) == side && StackBaseline(null, null) == root &&
    StackBaseline(Bundle(side, "different", "core"), earlierRows) == earlierMain,
    "a stack uses the latest compatible main publication, including through a merge");
var lookups = new List<string>();
var selectedRows = NearestRows(["core", "libraries"], candidates, "measurer", commit =>
{
    lookups.Add(commit);
    return commit == merge ? null : commit == nearest ? nearer : older;
});
Require(lookups.SequenceEqual(candidates) && selectedRows["core"].Commit == nearest &&
    selectedRows["libraries"].Commit == root, "a missing base uses the nearest compatible rows per source");
var fallback = Compare(selectedRows["core"].Rows, Tree("head", Proof("core", 12_000_000)), []);
var heading = Markdown(fallback, "core", merge, selectedRows["core"].Commit);
Require(fallback.Failed && heading.Contains($"ancestor `{nearest}` of merge base `{merge}`"),
    "an ancestor comparison names both commits and still detects regressions");
var current = Bundle(merge, "measurer", "core");
Require(NearestRows(["core"], candidates, "measurer", commit =>
    commit == merge ? current : throw new InvalidOperationException("unneeded lookup"))["core"].Commit == merge,
    "a complete merge base stops the search");
var empty = Bundle(merge, "measurer");
Require(NearestRows(["core"], candidates, "measurer", commit =>
    commit == merge ? empty : nearer)["core"].Commit == nearest, "an empty publication does not stop the search");
var incompatible = Bundle(merge, "changed measurer", "core");
Require(NearestRows(["core"], candidates, "measurer", commit =>
    commit == merge ? incompatible : nearer)["core"].Commit == nearest,
    "a publication by another measurer cannot mask compatible ancestor rows");
var missingOutput = Path.Combine(scratch, "missing");
var stepOutput = Path.Combine(scratch, "github-output");
(int Code, string Log) RunReport(params string[] publication)
{
    File.WriteAllText(stepOutput, "");
    var originalOut = Console.Out;
    using var log = new StringWriter();
    try
    {
        Console.SetOut(log);
        var code = ProofCostReport.Run(["report", "--sources", "[\"core\",\"loops\"]", "--merge-base", merge,
            "--head-rows", Path.Combine(scratch, "head"), "--output", missingOutput,
            "--github-output", stepOutput, .. publication]);
        return (code, log.ToString());
    }
    finally { Console.SetOut(originalOut); }
}
var absent = RunReport();
Require(absent.Code == 0 && !absent.Log.Contains("Proof cost passed") &&
    File.ReadAllText(stepOutput) == "uncompared=core,loops\n",
    "no eligible base requests a neutral check naming every source");
Require(File.ReadAllText(Path.Combine(missingOutput, "core.md")).Contains("core (not compared)"),
    "the report names the source that could not be compared");
var compatible = Bundle(merge, MeasurerKey(), "core");
string[] publicationArgs = ["--published", compatible.Path, "--sha256", compatible.Digest];
Require(RunReport(publicationArgs).Code == 0 && File.ReadAllText(stepOutput) == "uncompared=loops\n",
    "a partial comparison names only the missing source");
RowsFile("head", "core", Proof("core", 12_000_000));
Require(RunReport(publicationArgs).Code == 1 && File.ReadAllText(stepOutput) == "",
    "a measured regression takes precedence over missing baselines");
RowsFile("head", "core", Proof("core", 10_000_000));
var complete = Bundle(merge, MeasurerKey(), "core", "loops");
var measured = RunReport("--published", complete.Path, "--sha256", complete.Digest);
Require(measured.Code == 0 && measured.Log.Contains("2 sources compared") && File.ReadAllText(stepOutput) == "",
    "a complete comparison passes without requesting a neutral check");
RowsFile("head", "loops");
Require(RunReport().Code == 1 && File.ReadAllText(stepOutput) == "",
    "a missing baseline cannot hide an empty head measurement");

// The measurement reads a verified output's proof only from a certificate a default run accepts.
var certificateRoot = Path.Combine(scratch, "certificates");
var certificateLibrary = Path.Combine(scratch, "certificate-library");
Directory.CreateDirectory(certificateLibrary);
File.WriteAllText(Path.Combine(certificateLibrary, "CIL.olean"), "");
var validCertificate = JsonSerializer.Serialize(new Report(CertificateSchema, "assembly", "identity",
    "ExampleProof.correctness", [], "audit", new(StringComparer.Ordinal), BindingSection.Default));
Require(CertificateProblem(validCertificate, BindingMode.Default) is null,
    "the measurement's sample certificate is one a default run accepts");
foreach (var certificate in CertificateCases.AcceptedDeep(validCertificate))
    Require(CertificateProblem(certificate, BindingMode.Deep) is null,
        "a deep certificate accepts valid digests and settled outcomes");
var acceptedMalformed = CertificateCases.RefusedDeep(validCertificate)
    .Where(test => CertificateProblem(test.Text, BindingMode.Deep) is null).Select(test => test.Case).ToArray();
Require(acceptedMalformed.Length == 0,
    "deep metadata refuses malformed values: " + string.Join(", ", acceptedMalformed));
var refusedCertificates = CertificateCases.Refused(validCertificate).ToArray();
foreach (var (index, (_, text)) in refusedCertificates.Index())
{
    var refusedOutput = Path.Combine(certificateRoot, "case" + index);
    Directory.CreateDirectory(refusedOutput);
    File.WriteAllText(Path.Combine(refusedOutput, "Extracted.lean"), "");
    File.WriteAllText(Path.Combine(refusedOutput, "verified.json"), text);
}
var refusedMeasurement = Measure(scratch, certificateLibrary, Path.Combine(scratch, "certificate-work"), false,
    [certificateRoot], [], 1, "certificates");
foreach (var (index, (name, _)) in refusedCertificates.Index())
    Require(refusedMeasurement.Unmeasured.Any(lost => lost.Group == "case" + index &&
        lost.Reason.StartsWith("the report is not a certificate verify accepts", StringComparison.Ordinal)),
        "a report with " + name + " is not measured");
Require(refusedMeasurement.Rows.Count == 0, "no module of an output with a refused certificate is measured");
var missingOutputCost = Compare(Tree("base", Module(1, 100, "case0/Extracted")),
    refusedMeasurement with { Rows = [Proof("kept", 1)] }, []);
Require(missingOutputCost.Failures.Single().Contains("case0"),
    "a refused certificate cannot hide every measured module of an output");
Directory.Delete(scratch, true);

Console.WriteLine("All proof cost checks passed.");
