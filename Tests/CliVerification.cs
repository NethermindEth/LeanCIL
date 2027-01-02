#!/usr/bin/env dotnet
#:property PublishAot=false
#:include ExampleRejections.cs
#:include ../scripts/Verification/Verification.cs
#:include ../scripts/Checking/DeepChecks.cs
#:include ../scripts/Checking/FailureReports.cs
#:include ../scripts/Checking/BindingImage.cs
#:include ../scripts/Checking/DeepCheckInputs.cs
#:include ../scripts/Consumer/ConsumerVerification.cs
#:include ../scripts/Checking/LeanDiagnostics.cs

using System.Text.Encodings.Web;
using System.Text.Json;
using System.Text.Json.Nodes;
using System.Text.RegularExpressions;

var executable = args.FirstOrDefault(arg => !arg.StartsWith("--", StringComparison.Ordinal));
var cli = executable is null
    ? new[] { "dotnet", At("Extractor/bin/Nethermind.LeanCIL.dll") }
    : new[] { Path.GetFullPath(executable) };
var output = At("artifacts/CliVerification");
var assembly = At("Examples/Assembly/bin/Examples.dll");
var proof = At("Examples/Proofs/Add.lean");
var settingsPath = Path.Combine(output, "verification.json");

if (args is not ["--binding"]) CheckGoalComparison();
if (args is ["--inspection"]) return;

// A run that does not exit as expected is reported with the tool's own output, not as the report file or
// JSON it never wrote.
var refused = (Code: 1, Output: "Invalid: boom\n  Stage: proof checking\n", Stdout: "", Stderr: "Invalid: boom\n");
if (FailureOf(() => Exited(refused, 0)) is not { } refusedMessage || !refusedMessage.Contains("exit code 0") ||
    !refusedMessage.Contains("got 1") || !refusedMessage.Contains("Invalid: boom\n  Stage: proof checking"))
    throw new InvalidOperationException("A run that failed was not reported with the tool's output.");

// Every assertion below runs against a prepared certified library, as CI supplies one, so the notices a
// first run prints while it builds the library never reach the stderr checks.
if (string.IsNullOrWhiteSpace(Environment.GetEnvironmentVariable("LEANCIL_CERTIFIED_LIBRARY")))
{
    var preparedLibrary = At("artifacts/CliCertifiedLibrary");
    if (Directory.Exists(preparedLibrary)) DeleteTree(preparedLibrary);
    using var producer = new Program();
    producer.PrepareCertifiedFingerprints();
    Environment.SetEnvironmentVariable("LEANCIL_CERTIFIED_LIBRARY_SHA256", producer.PrepareLibrary(preparedLibrary));
    Environment.SetEnvironmentVariable("LEANCIL_CERTIFIED_LIBRARY", preparedLibrary);
}

if (args is not ["--basic"])
{
    string[] forwarded = args is ["--binding"] ? [] : args;
    Run(["dotnet", "run", "--file", At("Tests/DeepCli.cs"), "--", .. forwarded], progress: "Deep verification CLI");
    if (args is ["--binding"]) return;
}
else args = [];

void Verified(params string[] options)
{
    var result = Execute([.. cli, "verify", output, .. options]);

    if (result.Code != 0 || WithoutStageProgress(result.Stderr).Length != 0 || !result.Stdout.StartsWith("Verified: ExampleProof.correctness") ||
        !result.Stdout.Contains("Statement:") || !result.Stdout.Contains("BitVec.toNat") ||
        !result.Stdout.Contains("(x y : CIL.W64)"))
        throw new InvalidOperationException("CLI proof failed: " + result.Output);

    // Authors read the statement in Lean notation, as Unicode, and the proof's own `#print` output.
    var entry = JsonSerializer.Deserialize<JsonElement>(File.ReadAllText(Path.Combine(output, "identity.json")))
        .GetProperty("entry").GetString();
    var stdout = result.Stdout.ReplaceLineEndings("\n");
    // Verify default runs emit no trace output when --trace is omitted.
    if (stdout.Contains("[CIL.step]") || stdout.Contains("Trace ("))
        throw new InvalidOperationException("verify without --trace printed a trace: " + result.Output);

    if (!stdout.Contains("\u2203 result,") || stdout.Contains("Exists fun") || stdout.Contains("HMod.hMod") ||
        !stdout.Contains($"  Subject: {entry} (method 0) via CIL.Safety.invoke\n") ||
        !stdout.Contains($"  Extraction entry: {entry}\n") || stdout.Contains("  Entry:") ||
        !stdout.Contains("Add.lean:16:0: info: 'ExampleProof.correctness' depends on axioms"))
        throw new InvalidOperationException(
            "CLI verification did not print the readable statement, subject and messages: " + result.Output);

    // A default run checks no binding fact: its stages name no deep-check module, and its certificate lists
    // every fact as trusted, once each, in this order.
    if (result.Output.Contains("BindingAudit", StringComparison.Ordinal) ||
        result.Output.Contains("StrictBinding", StringComparison.Ordinal))
        throw new InvalidOperationException("A default verification ran a deep check: " + result.Output);
    var report = JsonSerializer.Deserialize<JsonElement>(File.ReadAllText(Path.Combine(output, "verified.json")));
    string[] bindingFacts =
    [
        "body-bytes", "metadata-rows", "member-links", "platform-type-kinds", "enum-underlying-types",
        "value-tuple-field-order", "object-fields", "layout-content", "dispatch-catalogs", "static-data",
        "generic-constraints", "public-key-tokens", "import-identities", "imported-layouts"
    ];
    var binding = report.GetProperty("binding");
    var facts = binding.GetProperty("facts").EnumerateArray().ToArray();
    if (binding.GetProperty("mode").GetString() != "default" ||
        binding.GetProperty("digests").ValueKind != JsonValueKind.Null ||
        binding.GetProperty("sources").ValueKind != JsonValueKind.Null ||
        binding.GetProperty("images").GetArrayLength() != 0 ||
        !facts.Select(fact => fact.GetProperty("id").GetString()).SequenceEqual(bindingFacts) ||
        facts.Any(fact => fact.GetProperty("status").GetString() != "trusted" ||
            fact.GetProperty("theorem").ValueKind != JsonValueKind.Null ||
            fact.GetProperty("reason").ValueKind != JsonValueKind.Null))
        throw new InvalidOperationException("The certificate does not list the 14 binding facts as trusted: " +
            binding.GetRawText());

    if (report.GetProperty("schema").GetInt32() != CertificateSchema ||
        !report.GetProperty("extractionAudit").GetString()!.Contains("Extracted.translation_valid"))
        throw new InvalidOperationException("Missing mandatory extraction certificate audit in report.");

    if (report.GetProperty("theorem").GetString() != "ExampleProof.correctness")
        throw new InvalidOperationException("Wrong theorem in CLI verification report.");

    if (!report.GetProperty("inputs").TryGetProperty("settings:" + Path.GetFullPath(settingsPath), out _))
        throw new InvalidOperationException("Verification settings are not bound to the report.");
}

// Build a disposable copy so the demonstration tests an actual source edit and rebuild.
var fixture = At("artifacts/CliDemoSource");
var demoAssembly = Path.Combine(fixture, "bin", "Examples.dll");
var addition = "Add(ulong x, ulong y) => unchecked(x + y)";
var subtraction = "Add(ulong x, ulong y) => unchecked(x - y)";
// Copies keep their sources' old timestamps, so an output an aborted run built from an edit would
// look current to MSBuild; staging starts from an empty directory instead.
void StageFixture()
{
    if (Directory.Exists(fixture)) Directory.Delete(fixture, true);
    Directory.CreateDirectory(fixture);
    foreach (var path in Directory.EnumerateFiles(At("Examples/Assembly")))
        if (Path.GetExtension(path) is ".cs" or ".csproj")
            File.Copy(path, Path.Combine(fixture, Path.GetFileName(path)), true);
    Run(["dotnet", "build", fixture, "-c", "Release"]);
}
StageFixture();

// Explicit proof selection becomes portable settings, separate from the generated report.
Run([.. cli, "extract", demoAssembly, "Arithmetic::Add(ulong,ulong)", output]);
Verified("--proof", proof);
var settings = File.ReadAllText(settingsPath);
if (Path.IsPathRooted(JsonSerializer.Deserialize<JsonElement>(settings).GetProperty("proof").GetString()!))
    throw new InvalidOperationException("Expected a relative proof path in verification settings.");
Console.WriteLine("PASS CLI proof selection, persistent settings and theorem statement");

// Without settings or --proof, verify uses the defaults (Proof.lean and ExampleProof.correctness) and
// never reads proof or theorem selection from an earlier verified.json.
File.Delete(settingsPath);
var defaultProofPath = Path.Combine(output, "Proof.lean");
try
{
    var unselected = Exited(Execute([.. cli, "verify", output]), 1);
    if (!unselected.Output.Contains("Proof file not found") ||
        !unselected.Output.Contains("Proof.lean", StringComparison.Ordinal) ||
        File.Exists(Path.Combine(output, "verified.json")))
        throw new InvalidOperationException("verify took its proof from an earlier certificate: " + unselected.Output);

    File.Copy(proof, defaultProofPath, overwrite: true);
    File.WriteAllText(Path.Combine(output, "verified.json"),
        """{"schema":5,"theorem":"LegacyProof.other","inputs":{"proof:Legacy.lean":"00"}}""");
    var defaultRun = Exited(Execute([.. cli, "verify", output]), 0);
    var defaultSettings = JsonSerializer.Deserialize<JsonElement>(File.ReadAllText(settingsPath));
    var defaultReport = JsonSerializer.Deserialize<JsonElement>(
        File.ReadAllText(Path.Combine(output, "verified.json")));
    if (!defaultRun.Stdout.StartsWith("Verified: ExampleProof.correctness", StringComparison.Ordinal) ||
        !defaultRun.Stdout.Contains("Proof.lean:16:0: info: 'ExampleProof.correctness' depends on axioms",
            StringComparison.Ordinal) ||
        defaultSettings.GetProperty("proof").GetString() != "Proof.lean" ||
        defaultSettings.GetProperty("theorem").GetString() != "ExampleProof.correctness" ||
        defaultReport.GetProperty("theorem").GetString() != "ExampleProof.correctness")
        throw new InvalidOperationException("verify did not use default Proof.lean and ExampleProof.correctness: " +
            defaultRun.Output);
}
finally
{
    File.Delete(defaultProofPath);
    File.WriteAllText(settingsPath, settings);
}
Console.WriteLine("PASS CLI verify uses default Proof.lean and ExampleProof.correctness despite verified.json");

// The prepared library serves a verification whose cache holds nothing: no notice on stderr, and no
// library built into the cache.
var emptyCache = At("artifacts/CliEmptyCache");
if (Directory.Exists(emptyCache)) DeleteTree(emptyCache);
var cold = Exited(Execute([.. cli, "verify", output], environment: new Dictionary<string, string>
    { ["LEANCIL_CACHE_DIR"] = emptyCache }), 0);
if (WithoutStageProgress(cold.Stderr).Length != 0 || !cold.Stdout.StartsWith("Verified: ExampleProof.correctness") ||
    // A library entry is a directory named by its key; only the verification results live beside it.
    Directory.Exists(emptyCache) &&
    Directory.EnumerateDirectories(emptyCache).Any(entry => Path.GetFileName(entry) != "success-v1"))
    throw new InvalidOperationException("A verification with an empty cache built or announced a library: " +
        cold.Output);
Console.WriteLine("PASS CLI verification with an empty library cache prints no first-run notice");

// Elaborator acceptance and an empty axiom list do not establish kernel validity.
// Test both a forged selected theorem and a normally checked theorem using a forged helper.
var auditOutput = At("artifacts/CliKernelAudit");
Run([.. cli, "extract", demoAssembly, "Arithmetic::Add(ulong,ulong)", auditOutput]);
foreach (var transitive in new[] { false, true })
{
    var maliciousProof = Path.Combine(auditOutput, "Unchecked.lean");
    var forgedName = transitive ? "ExampleProof.helper" : "ExampleProof.correctness";
    File.WriteAllText(maliciousProof, $$"""
        import Extracted
        import Lean
        set_option debug.skipKernelTC true
        run_cmd Lean.Elab.Command.liftCoreM <| Lean.addDecl (.thmDecl {
          name := `{{forgedName}}
          levelParams := []
          type := Lean.mkConst ``False
          value := Lean.mkConst ``True.intro
        })
        set_option debug.skipKernelTC false
        {{(transitive ? "theorem ExampleProof.correctness : False := ExampleProof.helper" : "")}}
        """);
    // A failed attempt must also invalidate an earlier report.
    File.WriteAllText(Path.Combine(auditOutput, "verified.json"), "stale report");
    var invalid = Execute([.. cli, "verify", auditOutput, "--proof", maliciousProof]);
    if (invalid.Code != 1 || invalid.Stdout.Length != 0 ||
        !invalid.Stderr.Contains("Stage: kernel replay") ||
        !invalid.Stderr.Contains("while replaying declaration") ||
        File.Exists(Path.Combine(auditOutput, "verified.json")))
        throw new InvalidOperationException("Unchecked theorem bypassed kernel replay: " + invalid.Output);
}
Console.WriteLine("PASS CLI kernel replay rejects unchecked theorems and transitive helpers");

// A false body check names the method and the part that differs: the same tactic the extraction's certificate
// uses, stated for a body whose method claims a maximum stack depth its bytes do not give.
var falseBody = Path.Combine(auditOutput, "FalseBody.lean");
File.WriteAllText(falseBody, """
    import Extracted
    theorem ExampleProof.falseBody : CIL.Extraction.bodyMatches Extracted.method0Body
        { Extracted.method0Original with maxStack := 99 } [] = true := by
      cil_body_decodes
    """.ReplaceLineEndings("\n") + "\n");
var falseCertificate = Execute([.. cli, "verify", auditOutput, "--proof", falseBody, "--theorem",
    "ExampleProof.falseBody"]);
var falseText = falseCertificate.Stderr.ReplaceLineEndings("\n");
if (falseCertificate.Code != 1 || falseCertificate.Stdout.Length != 0 || !falseText.Contains("Lean errors (") ||
    !falseText.Contains("Method System.UInt64 Examples.Arithmetic::Add(System.UInt64,System.UInt64): " +
        "the decoded method does not match its body bytes or metadata: the maximum stack depth differ"))
    throw new InvalidOperationException("verify did not name the method and the false body check: " +
        falseCertificate.Output);
Console.WriteLine("PASS CLI verify names the method and the part of a false body check");

// The unchanged addition contract must fail after changing + to - and rebuilding.
var methodsPath = Path.Combine(fixture, "Methods.cs");
var methods = File.ReadAllText(methodsPath);
// Retain the exact original assembly before changing the fixture in place.
var counterexamples = Directory.CreateDirectory(At("artifacts/CliAddCounterexample")).FullName;
var originalAssembly = Path.Combine(counterexamples, "Examples.dll");
File.Copy(demoAssembly, originalAssembly, overwrite: true);
File.WriteAllText(methodsPath, methods.Replace(addition, subtraction));
Run(["dotnet", "build", fixture, "-c", "Release"]);
var stale = Execute([.. cli, "check", output]);
if (stale.Code != 1 || !stale.Stderr.Contains("assembly has changed") || !stale.Stderr.Contains("Next: Rerun leancil extract"))
    throw new InvalidOperationException("Missing actionable stale-assembly diagnostic: " + stale.Output);

Run([.. cli, "extract", demoAssembly, "Arithmetic::Add(ulong,ulong)", output]);
var rejected = Execute([.. cli, "verify", output]);

if (rejected.Code != 1 || rejected.Stdout.Length != 0 || !WithoutStageProgress(rejected.Stderr).StartsWith("Invalid:") ||
    !rejected.Stderr.Contains("Lean errors (") || !rejected.Stderr.Contains("Stage: proof checking") ||
    !rejected.Stderr.Contains("Next:") || File.Exists(Path.Combine(output, "verified.json")) ||
    File.ReadAllText(settingsPath) != settings)
    throw new InvalidOperationException("Incorrect implementation was not rejected by the proof: " + rejected.Output);
RequireSourceLocations(rejected.Stderr, "Examples/Proofs/Add.lean:");
// The failure says how to see the goals, and `--goals` prints the goal before the tactic that failed in
// place of the proof's messages, which stay in their file.
const string GoalsHint = "  Goals: add --goals to print the goal at each `sorry` and failing tactic.\n";
var rejectedGoals = Execute([.. cli, "verify", output, "--goals"]);
var rejectedGoalsText = rejectedGoals.Stderr.ReplaceLineEndings("\n");
if (!rejected.Stderr.ReplaceLineEndings("\n").Contains(GoalsHint) || rejectedGoals.Code != 1 ||
    rejectedGoals.Stdout.Length != 0 || !rejectedGoalsText.Contains("  Stage: proof checking\n") ||
    rejectedGoalsText.Contains(GoalsHint) || !rejectedGoalsText.Contains("  Goals (2):\n") ||
    !RejectedAddGoal.IsMatch(rejectedGoalsText) ||
    !rejectedGoalsText.Contains("      ⊢ Except.map Prod.snd") || rejectedGoalsText.Contains(": info: ") ||
    !rejectedGoalsText.Contains("  Lean messages (2): artifacts/CliVerification/proof-messages.txt\n") ||
    !File.ReadAllText(Path.Combine(output, "proof-messages.txt")).Contains("depends on axioms"))
    throw new InvalidOperationException("verify --goals did not print the goal of the failing tactic: " +
        rejected.Stderr + rejectedGoals.Output);
// Tools read `--format json` instead: one record per Lean error, the same exit code, nothing on stderr.
RequireReport(Execute([.. cli, "verify", output, "--format", "json"]), 1, "WrongAdd.json", (output, "<output>"),
    (proof, "<proof>"));

Console.WriteLine("PASS CLI proof failure leaves no successful report and identifies its goals");

CheckExampleRefutations(cli, Path.Combine(counterexamples, "Refutations"),
    new ContractCheck("Arithmetic::Add(ulong,ulong)", originalAssembly, proof, "ExampleProof.holds",
        [new("subtraction", demoAssembly, File.ReadAllText(At("Examples/Proofs/WrongAdd.lean")))]));

// Fixing the implementation needs no repeated proof arguments or previous success report.
File.WriteAllText(methodsPath, methods);
Run(["dotnet", "build", fixture, "-c", "Release"]);
Run([.. cli, "extract", demoAssembly, "Arithmetic::Add(ulong,ulong)", output]);
Verified();
Console.WriteLine("PASS CLI verification settings survive failure and support recovery");
RequireReport(Execute([.. cli, "verify", output, "--format", "json"]), 0, "Verified.json", (output, "<output>"),
    (proof, "<proof>"));

// A loop proof missing its invariant reports the open obligation by its tag, and a path that misses its loop
// head reports the method, pc and instruction it reached and what differs, read from its failure record.
var loopOutput = At("artifacts/CliLoopReports");
Run([.. cli, "extract", demoAssembly, "Examples.Loops::Countdown(uint)", loopOutput]);
var countdown = File.ReadAllText(At("Examples/Proofs/Countdown.lean")).ReplaceLineEndings("\n");
var noInvariant = Path.Combine(loopOutput, "NoInvariant.lean");
File.WriteAllText(noInvariant, Edited(countdown, "    case invariant => trivial\n    case measure =>",
    "    case measure =>"));
RequireReport(Execute([.. cli, "verify", loopOutput, "--proof", noInvariant, "--format", "json"]), 1,
    "MissingInvariant.json", (loopOutput, "<output>"), (noInvariant, "<proof>"));
// The span drain checks its entry path against a stated loop head, whose stack the edit misstates.
var spanOutput = At("artifacts/CliSpanReports");
Run([.. cli, "extract", demoAssembly, "Examples.Loops::Drain(System.ReadOnlySpan`1<System.Int32>)", spanOutput]);
var wrongHead = Path.Combine(spanOutput, "WrongHead.lean");
File.WriteAllText(wrongHead, Edited(File.ReadAllText(At("Examples/Proofs/SpanDrain.lean")).ReplaceLineEndings("\n"),
    "(BitVec.ofNat 32 state.val.length))], memory", "(BitVec.ofNat 32 (state.val.length + 1)))], memory"));
RequireReport(Execute([.. cli, "verify", spanOutput, "--proof", wrongHead, "--format", "json"]), 1,
    "LoopHeadMismatch.json", (spanOutput, "<output>"), (wrongHead, "<proof>"));
var failedWalk = JsonNode.Parse(Exited(Execute([.. cli, "verify", spanOutput, "--proof", wrongHead,
    "--goals", "--format", "json"]), 1).Stdout)!;
var walkGoal = failedWalk["goals"]!.AsArray().First(goal => goal!["kind"]!.GetValue<string>() == "failing tactic")!;
var walkIndex = walkGoal["diagnostics"]!.AsArray().Single()!.GetValue<int>();
var stopped = failedWalk["failures"]![walkIndex]!;
var walkId = walkGoal["id"]!.GetValue<string>();
var inspectedWalk = InspectGoals(SaveGoalReport("walk", failedWalk), "--id", walkId);
if (walkGoal["nextAction"]?.GetValue<string>() != "inspect-missing-fact" ||
    stopped["missing"]?["shape"]?.GetValue<string>() != "targetState" ||
    stopped["cil"]?["ilOffset"]?.GetValue<int>() != 19 || stopped["suggestions"] is not JsonArray { Count: > 0 } ||
    !JsonNode.DeepEquals(inspectedWalk["diagnostics"]?[walkIndex], stopped) ||
    !JsonNode.DeepEquals(inspectedWalk["obligations"]?[0], walkGoal))
    throw new InvalidOperationException("The failing walk lost the diagnostic for its missing fact.");
failedWalk["revision"]!["proofSha256"] = new string('b', 64);
var staleWalk = Execute([.. cli, "obligations", SaveGoalReport("changed-walk", failedWalk), "--id", walkId]);
if (staleWalk.Code != 1 || !staleWalk.Stderr.Contains("Unknown or stale obligation id", StringComparison.Ordinal))
    throw new InvalidOperationException("A changed proof revision must reject the original walk's ID as stale.");
// The record is requested only by `--format json`; the default report is the error alone.
var wrongHeadText = Execute([.. cli, "verify", spanOutput, "--proof", wrongHead]);
if (wrongHeadText.Code != 1 || !wrongHeadText.Stderr.Contains("cil_loop_steps: target state not matched at pc 7") ||
    wrongHeadText.Stderr.Contains("[LeanCIL failure"))
    throw new InvalidOperationException("The default report changed for a loop failure: " + wrongHeadText.Output);
Console.WriteLine("PASS CLI --format json reports each failure with its obligation, pc and state, and success");

// `--trace` passes each step the proof takes through, apart from the proof's messages, in text and in JSON,
// with each tactic's step count and the obligations it left; without it the report has no trace.
var countdownProof = At("Examples/Proofs/Countdown.lean");
var traced = Execute([.. cli, "verify", loopOutput, "--proof", countdownProof, "--trace"]);
var tracedText = traced.Stdout.ReplaceLineEndings("\n");
var tracedMessages = tracedText[..Math.Max(0, tracedText.IndexOf("  Trace (", StringComparison.Ordinal))];
if (traced.Code != 0 || !tracedText.Contains("  Trace (") || tracedText.Contains("Untraced") ||
    !tracedText.Contains("Countdown.lean:31:4: [CIL.step] pc 0: CIL.Instruction.ldarg 0\n") ||
    !tracedText.Contains("[CIL.step] cil_loop_finish took ") || tracedMessages.Contains("[CIL.step]") ||
    // Each tactic reports its step count once, at its own position.
    tracedText.Split("Countdown.lean:31:4: [CIL.step] cil_loop_recurse took ").Length != 2)
    throw new InvalidOperationException("verify --trace did not report the steps apart: " + traced.Output);
var tracedReport = JsonNode.Parse(Exited(Execute([.. cli, "verify", loopOutput, "--proof", countdownProof, "--trace",
    "--format", "json"]), 0).Stdout) as JsonObject;
var steps = tracedReport?["trace"]?.AsArray().Select(step => step!["text"]!.GetValue<string>()).ToArray() ?? [];
    if (steps.Length == 0 || !steps.All(step => step.StartsWith("[CIL.step] ", StringComparison.Ordinal)) ||
        tracedReport!["unknown"]!.AsObject().ContainsKey("trace") ||
        tracedReport["messages"]!.AsArray().Any(message => message!["text"]!.GetValue<string>().Contains("[CIL.step]")))
        throw new InvalidOperationException("verify --trace --format json did not report the steps in `trace`: " +
            tracedReport?.ToJsonString());
Console.WriteLine("PASS CLI --trace reports each step apart from the proof's messages, and only when asked");

// A proof stuck on a class instance names the object evidence it lacks: the entry of `DepositBoth` checks each
// account argument before its `callvirt` can throw, so an account the statement says nothing of stops it.
var objectOutput = At("artifacts/CliObjectReports");
Run([.. cli, "extract", demoAssembly, "Examples.Objects::DepositBoth(Examples.Account,Examples.Account,ulong)",
    objectOutput]);
var depositBothProof = At("Examples/Proofs/DepositBoth.lean");
var unformed = Path.Combine(objectOutput, "UnformedAccount.lean");
File.WriteAllText(unformed, Edited(File.ReadAllText(depositBothProof).ReplaceLineEndings("\n"),
    " (amount : W64)\n    (secondLive : LiveObject memory second) :\n", " (amount : W64) :\n"));
RequireReport(Execute([.. cli, "verify", objectOutput, "--proof", unformed, "--theorem",
    "ExampleProof.first_null_throws", "--format", "json"]), 1, "UnformedAccount.json", (objectOutput, "<output>"),
    (unformed, "<proof>"));
// The trace shows the receiver-checked call and the exception it throws on a null receiver.
var objectTrace = Exited(Execute([.. cli, "verify", objectOutput, "--proof", depositBothProof, "--theorem",
    "ExampleProof.first_null_throws", "--trace"]), 0).Stdout.ReplaceLineEndings("\n");
var depositExtraction = File.ReadAllText(Path.Combine(objectOutput, "Extracted.lean"));
var nullReceiverCall = objectTrace.Split("[CIL.step] ").Skip(1).Any(entry =>
    entry.StartsWith("pc 2: CIL.Instruction.callvirt", StringComparison.Ordinal) &&
    entry.Contains("name := name!\"Deposit\", hasThis := true", StringComparison.Ordinal) &&
    entry.Contains("changes faults: ExecutionFault.thrown CIL.ExceptionType.nullReference\n", StringComparison.Ordinal));
if (!nullReceiverCall || !depositExtraction.Contains("def method0Link2 : Link := .direct 1", StringComparison.Ordinal))
    throw new InvalidOperationException("verify --trace did not show the null receiver's call: " + objectTrace);
Console.WriteLine("PASS CLI reports a proof stuck on a class instance and traces its receiver-checked call");

// This theorem proves invalid memory access cannot produce a successful execution.
var memoryOutput = At("artifacts/CliMemory");
Run([.. cli, "extract", assembly, "Arithmetic::PastEnd(ulong&)", memoryOutput]);
var memory = Execute([.. cli, "verify", memoryOutput, "--proof", At("Examples/Proofs/PastEnd.lean")]);
if (memory.Code != 0 || WithoutStageProgress(memory.Stderr).Length != 0 || !memory.Stdout.Contains("Statement:") ||
    !memory.Stdout.Contains("fuel") || !memory.Stdout.Contains("Except.ok"))
    throw new InvalidOperationException("Missing checked invalid-access theorem: " + memory.Output);
Console.WriteLine("PASS CLI invalid memory-access theorem");

// The tool ships only CIL; a proof importing a repository fixture must name it, not fail inside Lake.
foreach (var module in new[] { "Tests.Support", "Examples.Support" })
{
    var fixtureProof = Path.Combine(auditOutput, "Fixture.lean");
    File.WriteAllText(fixtureProof, $"import Extracted\nimport {module}\n");
    var fixtureImport = Exited(Execute([.. cli, "verify", auditOutput, "--proof", fixtureProof]), 1);
    var failure = JsonSerializer.Deserialize<JsonElement>(File.ReadAllText(Path.Combine(auditOutput, "failed.json")));
    if (fixtureImport.Code != 1 || !fixtureImport.Stderr.Contains("Stage: proof selection") ||
        !fixtureImport.Stderr.Contains($"imports {module}, a LeanCIL repository module") ||
        failure.GetProperty("kind").GetString() != "invalid-request")
        throw new InvalidOperationException("Repository fixture import was not rejected by name: " + fixtureImport.Output);
}
Console.WriteLine("PASS CLI rejects proofs importing repository fixtures the tool does not ship");

// Query commands are how authors explore the API: their output must survive a failed audit, located
// in the author's file, and long output must say where the rest is rather than vanish.
var queryProof = Path.Combine(auditOutput, "Query.lean");
File.WriteAllText(queryProof, "import Extracted\n#check CIL.Safety.invoke\n" +
    string.Concat(Enumerable.Range(0, 70).Select(i => $"#eval {i} + 1000\n")));
var query = Execute([.. cli, "verify", auditOutput, "--proof", queryProof]);
var queryErrors = query.Stderr.ReplaceLineEndings("\n");
var fullMessages = Path.Combine(auditOutput, "proof-messages.txt");
if (query.Code != 1 || !queryErrors.Contains("Stage: theorem audit") ||
    !queryErrors.Contains("Query.lean:2:0: info: CIL.Safety.invoke (program : CIL.Program) (fuel method : Nat)") ||
    !queryErrors.Contains("Except CIL.Safety.LocatedFault (CIL.Safety.Memory \u00d7 List CIL.Safety.Value)\n") ||
    !queryErrors.Contains("Query.lean:3:0: info: 1000\n") || queryErrors.Contains("info: 1069\n") ||
    !queryErrors.Contains(" more lines in artifacts/CliKernelAudit/proof-messages.txt\n") ||
!File.ReadAllText(fullMessages).Contains("info: 1069\n"))
    throw new InvalidOperationException("Proof query output was not shown with its location: " + query.Output);
Console.WriteLine("PASS CLI shows located #check and #eval output and keeps long output in proof-messages.txt");

// The report names the method a theorem is about, not the extraction entry, and claims nothing for an open index.
var subjectOutput = At("artifacts/CliSubjects");
Run([.. cli, "extract", demoAssembly, "Examples.Loops::TallyTwice(uint)", subjectOutput]);
var subjectProof = Path.Combine(subjectOutput, "Subjects.lean");
File.WriteAllText(subjectProof, """
    import Extracted
    import CIL.MethodIdentity
    import CIL.Safety.MethodContract
    namespace ExampleProof
    bind_method tally tallyBody := "System.UInt32 Examples.Loops::TallyTwice(System.UInt32)"
    bind_callee addTwo addTwoBody := "System.UInt32 Examples.Loops::AddTwo(System.UInt32)" from tallyBody
    theorem helper (contract : CIL.Safety.MethodContract CIL.W32 CIL.W32)
        (holds : contract.Holds Extracted.program addTwo) : contract.Holds Extracted.program addTwo := holds
    theorem unfixed (contract : CIL.Safety.MethodContract CIL.W32 CIL.W32) (method : Nat)
        (holds : contract.Holds Extracted.program method) : contract.Holds Extracted.program method := holds
    end ExampleProof
    """);
const string addTwo =
    "System.UInt32 Examples.Loops::AddTwo(System.UInt32) (method 1) via CIL.Safety.MethodContract.Holds";
var helper = Exited(Execute([.. cli, "verify", subjectOutput, "--proof", subjectProof, "--theorem",
    "ExampleProof.helper"]), 0).Stdout.ReplaceLineEndings("\n");
if (!helper.Contains($"  Subject: {addTwo}\n") || !helper.Contains($"  Premise: {addTwo}\n") ||
    helper.Contains("Subject: System.UInt32 Examples.Loops::TallyTwice") ||
    !helper.Contains("  Extraction entry: System.UInt32 Examples.Loops::TallyTwice(System.UInt32)\n"))
    throw new InvalidOperationException("Helper theorem was not labelled by its subject: " + helper);
var unfixed = Exited(Execute([.. cli, "verify", subjectOutput, "--theorem", "ExampleProof.unfixed"]), 0)
    .Stdout.ReplaceLineEndings("\n");
if (!unfixed.Contains("  Subject: a method index the statement does not fix via CIL.Safety.MethodContract.Holds\n") ||
    unfixed.Contains("Examples.Loops::AddTwo") || unfixed.Contains("Subject: System.UInt32"))
    throw new InvalidOperationException("An unfixed method index was labelled as a specific method: " + unfixed);
Console.WriteLine("PASS CLI labels a theorem by the methods its statement names");

// A reviewer reads what was proved from the report: the proof's own definitions the statement names are
// printed from their elaborated bodies and recorded in the certificate, so changing one changes both.
var specificationOutput = At("artifacts/CliSpecification");
Run([.. cli, "extract", demoAssembly, "Arithmetic::Add(ulong,ulong)", specificationOutput]);
var specifiedProof = Path.Combine(specificationOutput, "Specified.lean");
const string SumText = "def ExampleProof.Sum (x y : CIL.W64) : Nat := (BitVec.toNat x + BitVec.toNat y) % 2 ^ 64";
foreach (var (postcondition, evidence, printed, checkReuseAndJson) in new[]
    {
        ("result.toNat = Sum x y", "BitVec.toNat_add x y", "BitVec.toNat result = ExampleProof.Sum x y", true),
        ("Sum x y = result.toNat", "(BitVec.toNat_add x y).symm", "ExampleProof.Sum x y = BitVec.toNat result", false)
    })
{
    File.WriteAllText(specifiedProof, $$"""
        import Extracted

        open CIL
        namespace ExampleProof

        def Sum (x y : W64) : Nat := (x.toNat + y.toNat) % 2^64

        def Postcondition (x y result : W64) : Prop := {{postcondition}}

        def unused : Nat := 0

        theorem correctness (x y : W64) :
            ∃ result : W64,
              (CIL.Safety.invoke Extracted.program 4 0
                [.scalar (.i64 x), .scalar (.i64 y)] Safety.Memory.empty).map Prod.snd =
                  .ok [.scalar (.i64 result)] ∧
              Postcondition x y result := by
          refine ⟨x + y, ?_, {{evidence}}⟩
          rfl

        #print axioms correctness
        end ExampleProof
        """);
    var postconditionText =
        $"def ExampleProof.Postcondition (x y result : CIL.W64) : Prop := {printed}";
    // On the first variant also verify cache reuse and JSON output; on the second verify specification updates.
    var reuseRuns = checkReuseAndJson ? new[] { false, true } : [false];
    foreach (var reuse in reuseRuns)
    {
        var specified = Exited(Execute([.. cli, "verify", specificationOutput, "--proof", specifiedProof]), 0);
        var recorded = JsonNode.Parse(File.ReadAllText(Path.Combine(specificationOutput, "verified.json")))!
            ["specification"]?.AsArray().Select(definition =>
                (definition!["name"]!.GetValue<string>(), definition["text"]!.GetValue<string>())).ToArray() ?? [];
        if (specified.Code != 0 || !specified.Stdout.ReplaceLineEndings("\n").Contains(
                $"  Specification:\n    {postconditionText}\n    {SumText}\n  Lean messages") ||
            specified.Stdout.Contains("unused") || !recorded.SequenceEqual(
                [("ExampleProof.Postcondition", postconditionText), ("ExampleProof.Sum", SumText)]))
            throw new InvalidOperationException(
                $"The report does not show the specification the theorem uses (reused: {reuse}): " +
                specified.Output + string.Join('\n', recorded));
    }
    if (checkReuseAndJson)
    {
        var withGoals = JsonNode.Parse(Exited(Execute([.. cli, "verify", specificationOutput, "--proof",
            specifiedProof, "--goals", "--format", "json"]), 0).Stdout)!;
        if (withGoals["goals"] is not JsonArray { Count: 0 } ||
            InspectGoals(SaveGoalReport("verified", withGoals))["observation"]?.GetValue<string>() != "no-open-goals")
            throw new InvalidOperationException("A verified proof reported unresolved obligations.");
        var verified = JsonNode.Parse(Exited(Execute([.. cli, "verify", specificationOutput, "--proof",
            specifiedProof, "--format", "json"]), 0).Stdout)!;
        var specifiedJson = verified["specification"]?.AsArray();
        if (specifiedJson is not { Count: 2 } || specifiedJson[0]!["text"]!.GetValue<string>() != postconditionText)
            throw new InvalidOperationException("verify --format json does not report the specification: " +
                specifiedJson?.ToJsonString());
        var definitions = verified["proofGraph"]!["nodes"]!.AsArray()
            .Where(node => node!["kind"]!.GetValue<string>() == "definition").ToArray();
        if (definitions.Length != specifiedJson.Count || definitions.Where((node, index) =>
            node!["evidence"]!.GetValue<string>() != "display" ||
            !JsonNode.DeepEquals(node["detail"], specifiedJson[index])).Any())
            throw new InvalidOperationException("The graph must keep displayed definitions separate from proofs.");
    }
}
Console.WriteLine("PASS CLI prints and records the specification a theorem is stated with, and a changed one");

// A proof checked inside a consumer package is read by its author exactly like a standalone one, fresh or cached.
var consumerRoot = At("artifacts/CliConsumer");
if (Directory.Exists(consumerRoot)) DeleteTree(consumerRoot);
var consumerPackage = Path.Combine(consumerRoot, "Package");
Directory.CreateDirectory(Path.Combine(consumerPackage, "Proofs"));
var revision = Execute(["git", "-C", Root, "rev-parse", "HEAD"]).Stdout.Trim();
File.WriteAllText(Path.Combine(consumerPackage, "lakefile.toml"), $$"""
    name = "consumer"
    [[require]]
    name = "leancil"
    git = {{JsonSerializer.Serialize(Root.Replace('\\', '/'))}}
    rev = "{{revision}}"
    [[lean_lib]]
    name = "Proofs"
    """);
File.Copy(At("lean-toolchain"), Path.Combine(consumerPackage, "lean-toolchain"));
var consumerProof = Path.Combine(consumerPackage, "Proofs", "Add.lean");
File.Copy(proof, consumerProof);
Run(["lake", "update"], consumerPackage);
var consumerOutput = Path.Combine(consumerRoot, "Extraction");
Run([.. cli, "extract", demoAssembly, "Arithmetic::Add(ulong,ulong)", consumerOutput]);
var consumerEntry = JsonSerializer.Deserialize<JsonElement>(
    File.ReadAllText(Path.Combine(consumerOutput, "identity.json"))).GetProperty("entry").GetString();
// Check fresh consumer verification and cache-backed reuse without a third redundant pass.
foreach (var (options, cached) in new[]
    { (new[] { "--fresh" }, (bool?)false), (Array.Empty<string>(), (bool?)null) })
{
    var consumer = Exited(Execute([.. cli, "verify", consumerOutput, "--proof", consumerProof,
        "--proof-root", consumerPackage, .. options]), 0);
    var consumerText = consumer.Stdout.ReplaceLineEndings("\n");
    var libraryBuild = JsonSerializer.Deserialize<JsonElement>(
        File.ReadAllText(Path.Combine(consumerOutput, "verified.json"))).GetProperty("libraryBuild").GetString();
    if (consumer.Code != 0 || (cached is { } reused && (libraryBuild == "consumer-proof-cache") != reused) ||
        !consumerText.Contains("∃ result,") || consumerText.Contains("Exists fun") ||
        consumerText.Contains("Subject: not identified") ||
        !consumerText.Contains($"  Subject: {consumerEntry} (method 0) via CIL.Safety.invoke\n") ||
        !consumerText.Contains("  Lean messages (2):\n") ||
        !consumerText.Contains("Add.lean:16:0: info: 'ExampleProof.correctness' depends on axioms"))
        throw new InvalidOperationException(
            "Consumer verification did not print the readable statement, subject and messages: " + consumer.Output);
}
Console.WriteLine("PASS CLI prints the readable statement, subject and Lean messages for --proof-root proofs");

// Query output is what an author reads while a proof is unfinished, so a failed check must still show it.
// Messages are proof-authored, so a terminal escape or carriage return must not overwrite report lines.
var unfinishedProof = Path.Combine(consumerPackage, "Proofs", "Unfinished.lean");
File.WriteAllText(unfinishedProof, "import Extracted\n#eval 1000 + 234\n" +
    "#eval IO.println \"kept\\x1b[2K\\rVerified\"\n" +
    "theorem ExampleProof.correctness : False := by\n  exact trivial\n");
var unfinished = Execute([.. cli, "verify", consumerOutput, "--proof", unfinishedProof,
    "--proof-root", consumerPackage]);
var unfinishedText = unfinished.Stderr.ReplaceLineEndings("\n");
if (unfinished.Code != 1 || !unfinishedText.Contains("Stage: proof checking") ||
    !unfinishedText.Contains("  Lean messages (2):\n") ||
    !unfinishedText.Contains("Unfinished.lean:2:0: info: 1234\n") ||
    !unfinishedText.Contains("Unfinished.lean:3:0: info: kept\\u001B[2K\\u000DVerified\n") ||
    unfinishedText.Contains('\u001B') || unfinishedText.Contains('\r'))
    throw new InvalidOperationException("A failed --proof-root check hid or passed through the proof's messages: " +
        unfinished.Output);
RequireSourceLocations(unfinishedText,
    "artifacts/CliConsumer/Package/Proofs/Unfinished.lean:5:2 (building Proofs.Unfinished)");
// The failed package check reaches a reader that expected it to pass as the tool's output, not as a missing report.
if (FailureOf(() => Exited(unfinished, 0)) is not { } unfinishedFailureText ||
    !unfinishedFailureText.Contains("got 1") || !unfinishedFailureText.Contains("Stage: proof checking"))
    throw new InvalidOperationException("A failed --proof-root check was not reported with the tool's output.");
// A package's proof shows its goals as a standalone one does.
var unfinishedGoals = Execute([.. cli, "verify", consumerOutput, "--proof", unfinishedProof,
    "--proof-root", consumerPackage, "--goals"]).Stderr.ReplaceLineEndings("\n");
if (!unfinishedGoals.Contains("  Goals (1):\n" +
        "    artifacts/CliConsumer/Package/Proofs/Unfinished.lean:5:2: failing tactic\n      ⊢ False\n") ||
    unfinishedGoals.Contains("[LeanCIL goal"))
    throw new InvalidOperationException("verify --goals did not print a --proof-root proof's goal: " +
        unfinishedGoals);
// A hole in a package's proof is reported as open goals too, although the package's audit refuses it first.
var holeProof = Path.Combine(consumerPackage, "Proofs", "Hole.lean");
File.WriteAllText(holeProof, "import Extracted\ntheorem ExampleProof.correctness : 1 + 1 = 2 := by\n  sorry\n");
var hole = Execute([.. cli, "verify", consumerOutput, "--proof", holeProof, "--proof-root", consumerPackage,
    "--goals"]);
// A build that runs past the progress interval reports its stage first, as it does under machine load.
var holeText = WithoutStageProgress(hole.Stderr.ReplaceLineEndings("\n"));
if (hole.Code != 1 ||
    !holeText.StartsWith("Invalid: 1 goal remains in artifacts/CliConsumer/Package/Proofs/Hole.lean.\n") ||
    !holeText.Contains("  Stage: open goals\n") || !holeText.Contains("  Goals (1):\n" +
        "    artifacts/CliConsumer/Package/Proofs/Hole.lean:3:2: sorry\n      ⊢ 1 + 1 = 2\n") ||
    JsonSerializer.Deserialize<JsonElement>(File.ReadAllText(Path.Combine(consumerOutput, "failed.json")))
        .GetProperty("kind").GetString() != "unsolved-goal")
    throw new InvalidOperationException("verify --goals did not report a --proof-root proof's hole as an open " +
        "goal: " + hole.Output);
// A --proof-root report cites the package's own file and module, as the text report does.
var unfinishedJson = Execute([.. cli, "verify", consumerOutput, "--proof", unfinishedProof,
    "--proof-root", consumerPackage, "--format", "json"]);
var unfinishedFailure = (JsonNode.Parse(unfinishedJson.Stdout) as JsonObject)?["failures"]?[0];
if (unfinishedJson.Code != 1 || WithoutStageProgress(unfinishedJson.Stderr).Length != 0 ||
    unfinishedFailure?["module"]?.GetValue<string>() != "Proofs.Unfinished" ||
    unfinishedFailure["source"]?["file"]?.GetValue<string>() != Path.GetFullPath(unfinishedProof))
    throw new InvalidOperationException("A --proof-root JSON report did not cite the package's file: " +
        unfinishedJson.Output);

// `verify-batch --format json` prints one document with each request's `verify --format json` report, and
// `--trace` adds each request's steps; the failing request is last, so the output keeps its settings.
var batchManifest = Path.Combine(consumerRoot, "requests.json");
File.WriteAllText(batchManifest, JsonSerializer.Serialize(new
{
    schema = 1, proofRoot = consumerPackage, requests = new object[]
    {
        new { output = consumerOutput, proof = consumerProof, theorem = "ExampleProof.correctness" },
        new { output = consumerOutput, proof = unfinishedProof, theorem = "ExampleProof.correctness" }
    }
}));
var batch = Execute([.. cli, "verify-batch", batchManifest, "--format", "json", "--trace"]);
var batchReport = JsonNode.Parse(batch.Stdout) as JsonObject;
var batchRequests = batchReport?["requests"]?.AsArray();
if (batch.Code != 1 || WithoutStageProgress(batch.Stderr).Length != 0 ||
    batchReport?["schema"]?.GetValue<int>() != 1 ||
    batchReport["passed"]?.GetValue<int>() != 1 || batchRequests is not { Count: 2 } ||
    batchRequests[0]!["status"]!.GetValue<string>() != "verified" ||
    batchRequests[0]!["report"]!["result"]!.GetValue<string>() != "verified" ||
    batchRequests[0]!["report"]!["trace"] is not JsonArray { Count: > 0 } verifiedSteps ||
    !verifiedSteps.All(step => step!["text"]!.GetValue<string>().StartsWith("[CIL.step] ", StringComparison.Ordinal)) ||
    batchRequests[1]!["status"]!.GetValue<string>() != "failed" ||
    batchRequests[1]!["report"]!["result"]!.GetValue<string>() != "failed" ||
    batchRequests[1]!["report"]!["failures"]?[0]?["source"]?["file"]?.GetValue<string>() !=
        Path.GetFullPath(unfinishedProof) ||
    // The verified request's report carries its certificate's binding section; the failing one issued none.
    batchRequests[0]!["report"]!["binding"]?["facts"] is not JsonArray { Count: 14 } batchFacts ||
    batchFacts.Any(fact => fact!["status"]!.GetValue<string>() != "trusted") ||
    batchRequests[1]!["report"]!["binding"] is not null)
    throw new InvalidOperationException("verify-batch --format json --trace did not print one report per request: " +
        batch.Output);
if (batchRequests[0]?["report"]?["proofGraph"] is not JsonObject verifiedGraph ||
    batchRequests[1]?["report"]?["proofGraph"] is not null)
    throw new InvalidOperationException("Only the certified request should report proof dependencies.");
var graphNodes = verifiedGraph["nodes"]!.AsArray();
var graphBinding = graphNodes.Single(node => node!["kind"]!.GetValue<string>() == "binding")!;
var summary = graphNodes.Single(node => node!["kind"]!.GetValue<string>() == "inputs")!["detail"]!;
if (!JsonNode.DeepEquals(graphBinding["detail"], batchRequests[0]!["report"]!["binding"]) ||
    summary["inputs"] is not null || summary["inputsSha256"]?.GetValue<string>().Length != 64)
    throw new InvalidOperationException("Default JSON should report bindings and a digest of the input map.");
var trusted = graphNodes.Single(node => node!["kind"]!.GetValue<string>() == "trusted-binding")!;
var expectedFacts = batchFacts.Select(fact => fact!["id"]!.GetValue<string>());
if (trusted["evidence"]!.GetValue<string>() != "assumption" ||
    !trusted["detail"]!["facts"]!.AsArray().Select(fact => fact!.GetValue<string>()).SequenceEqual(expectedFacts) ||
    !verifiedGraph["edges"]!.AsArray().Any(edge => edge!["from"]!.GetValue<string>() == "theorem" &&
        edge["relation"]!.GetValue<string>() == "assumes" && JsonNode.DeepEquals(edge["to"], trusted["id"])))
    throw new InvalidOperationException("Every trusted binding fact must be an explicit premise.");
Console.WriteLine("PASS CLI verify-batch reports each request as JSON and traces each request's steps");
Console.WriteLine("PASS CLI shows Lean messages, with control characters escaped, when a --proof-root proof fails");

// A proof whose multiline informational log ends with Lake's 0xC0000142 text must still succeed under both
// consumer check/verify paths and remain checked/verified inside a mixed batch whose sibling fails.
var logInfoProof = Path.Combine(consumerPackage, "Proofs", "LogInfoInit.lean");
File.WriteAllText(logInfoProof, File.ReadAllText(proof).ReplaceLineEndings("\n").Replace("open CIL\n",
    "open CIL\nrun_cmd Lean.logInfo \"Previous run output:\\nerror: Lean exited with code 3221225794\"\n"));
var logInfoVerify = Exited(Execute([.. cli, "verify", consumerOutput, "--proof", logInfoProof,
    "--proof-root", consumerPackage, "--fresh"]), 0);
var logInfoSingleManifest = Path.Combine(consumerRoot, "loginfo-single.json");
File.WriteAllText(logInfoSingleManifest, JsonSerializer.Serialize(new
{
    schema = 1, proofRoot = consumerPackage, requests = new object[]
    {
        new { output = consumerOutput, proof = logInfoProof, theorem = "ExampleProof.correctness" }
    }
}));
var logInfoCheck = Exited(Execute([.. cli, "verify-batch", logInfoSingleManifest, "--check", "--fresh",
    "--format", "json"]), 0);
var logInfoBatchManifest = Path.Combine(consumerRoot, "loginfo-batch.json");
File.WriteAllText(logInfoBatchManifest, JsonSerializer.Serialize(new
{
    schema = 1, proofRoot = consumerPackage, requests = new object[]
    {
        new { output = consumerOutput, proof = logInfoProof, theorem = "ExampleProof.correctness" },
        new { output = consumerOutput, proof = unfinishedProof, theorem = "ExampleProof.correctness" }
    }
}));
var logInfoBatch = Execute([.. cli, "verify-batch", logInfoBatchManifest, "--format", "json"]);
var logInfoBatchRequests = (JsonNode.Parse(logInfoBatch.Stdout) as JsonObject)?["requests"]?.AsArray();
var logInfoCheckBatch = Execute([.. cli, "verify-batch", logInfoBatchManifest, "--check", "--format", "json"]);
var logInfoCheckRequests = (JsonNode.Parse(logInfoCheckBatch.Stdout) as JsonObject)?["requests"]?.AsArray();
if (logInfoVerify.Code != 0 || logInfoCheck.Code != 0 || logInfoBatch.Code != 1 || logInfoCheckBatch.Code != 1 ||
    logInfoBatchRequests is not { Count: 2 } ||
    logInfoBatchRequests[0]!["status"]!.GetValue<string>() != "verified" ||
    logInfoBatchRequests[1]!["status"]!.GetValue<string>() != "failed" ||
    logInfoBatchRequests[1]?["report"]?["failures"]?[0]?["kind"]?.GetValue<string>()
        is null or "process-init-failed" ||
    logInfoCheckRequests is not { Count: 2 } ||
    logInfoCheckRequests[0]!["status"]!.GetValue<string>() != "checked" ||
    logInfoCheckRequests[1]!["status"]!.GetValue<string>() != "failed" ||
    logInfoCheckRequests[1]?["failure"]?["kind"]?.GetValue<string>() is null or "process-init-failed")
    throw new InvalidOperationException(
        "Multiline Lean.logInfo ending in 3221225794 falsely failed a successful consumer proof: " +
        logInfoBatch.Output + "\n" + logInfoCheckBatch.Output);
Console.WriteLine("PASS CLI keeps successful consumer proofs green when multiline info logs mention code 3221225794");

// A starting proof must elaborate yet be refused until its holes are filled, must never replace a
// file, and must refuse a stale extraction or a shape it cannot state rather than write a guess.
var outlines = At("artifacts/CliOutline");
if (Directory.Exists(outlines)) Directory.Delete(outlines, true);
var outlined = Path.Combine(outlines, "Add");
Run([.. cli, "extract", demoAssembly, "Arithmetic::Add(ulong,ulong)", outlined]);
var addOutline = Path.Combine(outlines, "AddProof.lean");
var written = Execute([.. cli, "new-proof", outlined, addOutline]);
if (written.Code != 0 || !written.Stdout.StartsWith("Wrote ") ||
    !written.Stdout.Contains("Holes: 3 obligations, 0 paths not outlined"))
    throw new InvalidOperationException("new-proof did not write the Add outline: " + written.Output);
var outlineText = File.ReadAllText(addOutline);
var refusalTrace = Path.Combine(outlines, "RefusalTrace");
var goalsTrace = Path.Combine(outlines, "GoalsTrace");
Dictionary<string, string> TraceEnvironment(string directory) => new()
{
    ["LEANCIL_TRACE_DIRECTORY"] = directory,
    ["LEANCIL_DISABLE_SUCCESS_CACHE"] = "true"
};
JsonElement[] AfterProofCheck(string directory)
{
    var records = Directory.EnumerateFiles(directory, "*.jsonl").SelectMany(File.ReadLines)
        .Select(line => JsonSerializer.Deserialize<JsonElement>(line))
        .OrderBy(record => record.GetProperty("startedAtUtc").GetDateTimeOffset()).ToArray();
    var proofChecks = records.Select((record, index) => (record, index)).Where(item =>
        item.record.GetProperty("stage").GetString()!.StartsWith("Checking Proof: ", StringComparison.Ordinal))
        .ToArray();
    if (proofChecks.Length != 1 || proofChecks[0].record.GetProperty("exitCode").GetInt32() != 0)
        throw new InvalidOperationException("Expected one successful proof check in " + directory);
    return records[(proofChecks[0].index + 1)..];
}
bool ReplaysOrAudits(JsonElement record) =>
    record.GetProperty("stage").GetString()!.Contains("replay", StringComparison.OrdinalIgnoreCase) ||
    Path.GetFileNameWithoutExtension(record.GetProperty("command")[0].GetString()) is
        "leanchecker" or "leancil-audit";
var refusedOutline = Execute([.. cli, "verify", outlined, "--proof", addOutline],
    environment: TraceEnvironment(refusalTrace));
if (refusedOutline.Code == 0 || !refusedOutline.Output.Contains("Unapproved proof axioms: sorryAx") ||
    refusedOutline.Output.Contains(": error"))
    throw new InvalidOperationException("The unedited Add outline was not refused for its holes alone: " +
        refusedOutline.Output);
// `--goals` prints the goal at each hole, once each in source order and without the proof's warnings, and
// ends the run at the proof check: the kernel replay and audit that refuse the file never start.
var normalizedOutline = outlineText.ReplaceLineEndings("\n");
var holes = OutlineGoalHole.Matches(normalizedOutline)
    .Select(hole => normalizedOutline[..hole.Index].Split('\n'))
    .Select(before => (Line: before.Length, Column: before[^1].Length)).ToArray();
var outlineGoals = Execute([.. cli, "verify", outlined, "--proof", addOutline, "--goals"],
    environment: TraceEnvironment(goalsTrace));
var outlineGoalsText = WithoutStageProgress(outlineGoals.Stderr.ReplaceLineEndings("\n"));
var reportedHoles = ReportedAddGoal.Matches(outlineGoalsText)
    .Select(goal => (Line: int.Parse(goal.Groups[1].Value), Column: int.Parse(goal.Groups[2].Value))).ToArray();
if (outlineGoals.Code != 1 || outlineGoals.Stdout.Length != 0 || holes.Length != 3 ||
    !reportedHoles.SequenceEqual(holes) || !outlineGoalsText.Contains("  Stage: open goals\n") ||
    !outlineGoalsText.StartsWith("Invalid: 3 goals remain in artifacts/CliOutline/AddProof.lean.\n") ||
    !outlineGoalsText.Contains("  Goals (3):\n") || !outlineGoalsText.Contains("      ⊢ Prop\n") ||
    outlineGoalsText.Contains("warning") || outlineGoalsText.Contains("Hint") ||
    outlineGoalsText.Contains("[LeanCIL goal") || File.Exists(Path.Combine(outlined, "verified.json")))
    throw new InvalidOperationException("verify --goals did not print one goal per hole in source order: " +
        outlineGoals.Output);
var refusalStages = AfterProofCheck(refusalTrace);
var goalsStages = AfterProofCheck(goalsTrace);
string Stages(JsonElement[] records) => string.Join("; ", records.Select(record =>
    $"{record.GetProperty("stage").GetString()} " +
    $"({Path.GetFileNameWithoutExtension(record.GetProperty("command")[0].GetString())})"));
if (!refusalStages.Any(ReplaysOrAudits) || goalsStages.Any(ReplaysOrAudits))
    throw new InvalidOperationException("verify --goals did not end at the proof check. After it, verify --goals " +
        $"ran [{Stages(goalsStages)}] and the refused verification ran [{Stages(refusalStages)}].");
// Observe one literal CIL position and one ordinary proposition in the same proof check as the outline.
var inspectProof = Path.Combine(outlines, "Inspect.lean");
File.WriteAllText(inspectProof, outlineText + "\n" + """
    private def observedAlias := Extracted.program
    open CIL.Safety in
    example (frame : Frame) (memory : Memory) :
        ∃ fuel result, run observedAlias fuel 0 0 [] frame [] memory = .ok result := by
      sorry
    example : True := by sorry
    """);
var outlineGoalsJson = JsonNode.Parse(Exited(Execute([.. cli, "verify", outlined, "--proof", inspectProof, "--goals",
    "--format", "json"]), 1).Stdout) as JsonObject;
var jsonGoals = outlineGoalsJson?["goals"]?.AsArray();
if (outlineGoalsJson?["result"]?.GetValue<string>() != "failed" ||
    outlineGoalsJson["stage"]?.GetValue<string>() != "open goals" ||
    outlineGoalsJson["failures"]?[0]?["kind"]?.GetValue<string>() != "unsolved-goal" ||
    jsonGoals is not { Count: 5 } || jsonGoals.Any(goal => goal!["kind"]!.GetValue<string>() != "sorry") ||
    !jsonGoals.Take(3).Select(goal => (goal!["line"]!.GetValue<int>(), goal["column"]!.GetValue<int>()))
        .SequenceEqual(holes) ||
    jsonGoals[3]?["method"]?["index"]?.GetValue<int>() != 0 ||
    jsonGoals[3]?["cil"]?["pc"]?.GetValue<int>() != 0 || jsonGoals[3]?["cil"]?["ilOffset"]?.GetValue<int>() != 0 ||
    jsonGoals[4]?["cil"] is not null || jsonGoals[4]?["unknown"]?["cil"] is null ||
    !jsonGoals[0]!["goal"]!.GetValue<string>().Contains("⊢ Prop") ||
    outlineGoalsJson["messages"]!.AsArray().Any(message =>
        message!["text"]!.GetValue<string>().Contains("[LeanCIL goal")) ||
    !outlineGoalsJson["rerun"]!.AsArray().Any(argument => argument!.GetValue<string>() == "--goals"))
    throw new InvalidOperationException("verify --goals --format json did not report each hole's goal: " +
        outlineGoalsJson?.ToJsonString());
Console.WriteLine("PASS CLI --goals prints one goal per hole in source order, starts no kernel replay or audit " +
    "after the proof check, and prints the goal of a failing tactic");

var observations = Path.Combine(outlines, "observations.json");
File.WriteAllText(observations, outlineGoalsJson.ToJsonString());
JsonObject InspectGoals(string report, params string[] options) =>
    JsonNode.Parse(Exited(Execute([.. cli, "obligations", report, .. options]), 0).Stdout)!.AsObject();
static string[] GoalIds(JsonNode result) =>
    [.. result["obligations"]!.AsArray().Select(goal => goal!["id"]!.GetValue<string>())];
static JsonObject ReverseKeys(JsonNode node) =>
    new(node.AsObject().Reverse().Select(pair => KeyValuePair.Create(pair.Key, pair.Value?.DeepClone())));
var observed = InspectGoals(observations);
var identifiers = GoalIds(observed);
if (observed["observation"]?.GetValue<string>() != "unproved" || observed["goalComparison"] is not null ||
    !JsonNode.DeepEquals(jsonGoals, observed["obligations"]) ||
    jsonGoals.Any(goal => goal?["nextAction"]?.GetValue<string>() != "fill-hole" ||
        goal["diagnostics"] is not JsonArray { Count: 0 }) ||
    identifiers.Distinct().Count() != 5 ||
    InspectGoals(observations, "--id", identifiers[3])["obligations"] is not JsonArray { Count: 1 } match ||
    match[0]?["cil"]?["pc"]?.GetValue<int>() != 0)
    throw new InvalidOperationException("Inspection lost a distinct goal or its instruction.");
var updated = Path.Combine(outlines, "updated.json");
var changedReport = outlineGoalsJson.DeepClone();
// A saved annotation cannot override the revision or invent diagnostic evidence.
changedReport["goals"]![3]!["id"] = identifiers[0];
changedReport["goals"]![3]!["nextAction"] = "inspect-missing-fact";
changedReport["goals"]![3]!["diagnostics"] = new JsonArray(0);
var savedRevision = changedReport["revision"]!.AsObject();
foreach (string field in new[] { "profile", "dependencies" })
    savedRevision[field] = ReverseKeys(savedRevision[field]!);
File.WriteAllText(updated, changedReport.ToJsonString());
var reordered = InspectGoals(updated, "--compare", observations, "--id", identifiers[3]);
if (!JsonNode.DeepEquals(reordered["obligations"]?[0], jsonGoals[3]) ||
    !JsonNode.DeepEquals(InspectGoals(updated, "--id", identifiers[0])["obligations"]?[0], jsonGoals[0]) ||
    reordered["changes"]?["profile"]?.GetValue<string>() != "same" ||
    reordered["changes"]?["dependencies"]?.GetValue<string>() != "same")
    throw new InvalidOperationException("Reordering JSON fields changed the observed inputs.");
savedRevision["proofSha256"] = new string('a', 64);
File.WriteAllText(updated, changedReport.ToJsonString());
var differences = InspectGoals(updated, "--compare", observations)["changes"]!;
if (differences["proof"]!.GetValue<string>() != "changed" ||
    differences["implementation"]!.GetValue<string>() != "same" ||
    differences["specification"]!.GetValue<string>() != "unknown" ||
    Execute([.. cli, "obligations", updated, "--id", identifiers[0]]).Code == 0 ||
    Execute([.. cli, "obligations", Path.Combine(outlined, "identity.json")]).Code == 0)
    throw new InvalidOperationException("Inspection confused a proof edit, unknown contract or stale handle.");
Console.WriteLine("PASS offline goal inspection distinguishes proof edits and rejects stale ids");

static string SaveGoalReport(string name, JsonNode report)
{
    var directory = Directory.CreateDirectory(At("artifacts/GoalComparison")).FullName;
    var path = Path.Combine(directory, name + ".json");
    File.WriteAllText(path, report.ToJsonString());
    return path;
}

// Two shapes occur at different proof positions. Only the first has an observed CIL location.
static JsonObject GoalReport()
{
    var digest = new string('a', 64);
    var instruction = new
    {
        file = "Proof.lean", line = 12, column = 0, kind = "sorry", goal = "x : Nat\n⊢ x = x",
        method = new { index = 0, signature = "Example::Run()" },
        cil = new { pc = 2, ilOffset = 5, source = new { file = "Example.cs", line = 7, column = 8 } }
    };
    var ordinary = new { file = "Proof.lean", line = 18, column = 2, kind = "sorry", goal = "⊢ True" };
    return JsonSerializer.SerializeToNode(new
    {
        schema = 2, result = "failed", theorem = "Example.correct", failures = Array.Empty<object>(),
        method = new { entry = "Example::Run()", assemblySha256 = digest },
        revision = new
        {
            profile = new { }, dependencies = new { }, proofSha256 = digest,
            extractionSha256 = digest, extractorSha256 = digest
        },
        goals = new object[] { instruction, ordinary, instruction, instruction }
    })!.AsObject();
}

static JsonNode RevisedGoalReport(JsonObject report)
{
    var revised = report.DeepClone();
    // An edited record with malformed optional evidence must still be inspectable by both transports.
    revised["failures"] = JsonSerializer.SerializeToNode(new object[]
    {
        new { source = "Proof.lean" },
        new { kind = 5, missing = "x", source = new { file = "Proof.lean", line = 12, column = 0 } },
        new { source = new { file = false, line = 12, column = 0 } },
        new { source = new { file = "Proof.lean", line = "12", column = 0 } },
        new { source = new { file = "Proof.lean", line = 0, column = 0 } },
        new { source = new { file = "Proof.lean", line = 12, column = "0" } },
        new { source = new { file = "Proof.lean", line = 12, column = -1 } }
    });
    revised["revision"]!["proofSha256"] = new string('b', 64);
    JsonNode Changed(Action<JsonNode> change)
    {
        var copy = report["goals"]![0]!.DeepClone();
        change(copy);
        return copy;
    }
    var plain = report["goals"]![1]!;
    revised["goals"] = new JsonArray(
        plain.DeepClone(),
        Changed(goal => goal["cil"] = ReverseKeys(goal["cil"]!)),
        plain.DeepClone(),
        Changed(goal => goal["goal"] = goal["goal"]!.GetValue<string>().ReplaceLineEndings("\r\n")),
        Changed(goal => goal["goal"] = "⊢ False"),
        Changed(goal => goal["kind"] = "unsolved"),
        Changed(goal => goal["file"] = "Other.lean"),
        Changed(goal => goal["line"] = 13),
        Changed(goal => goal["column"] = 5),
        Changed(goal => goal["method"]!["index"] = 1),
        Changed(goal => goal["method"]!["signature"] = "Example::Other()"),
        Changed(goal => goal["cil"]!["pc"] = 3),
        Changed(goal => goal["cil"]!["ilOffset"] = 6),
        Changed(goal => goal["cil"]!["source"]!["line"] = 8),
        Changed(goal => goal["cil"]!["source"] = null));
    return revised;
}

// Saved records exercise both transports without starting Lean or opening a proof package.
void CheckGoalComparison()
{
    var report = GoalReport();
    var revised = RevisedGoalReport(report);
    var earlier = SaveGoalReport("earlier", report);
    var current = SaveGoalReport("current", revised);
    var before = GoalIds(InspectGoals(earlier));
    var result = InspectGoals(current, "--compare", earlier);
    var after = GoalIds(result);
    if (before.Length != report["goals"]!.AsArray().Count || after.Length != revised["goals"]!.AsArray().Count ||
        before.Distinct().Count() != before.Length || after.Distinct().Count() != after.Length ||
        before.Intersect(after).Any() || result["changes"]?["proof"]?.GetValue<string>() != "changed")
        throw new InvalidOperationException("A repeated goal or a new proof revision lost its distinct ID.");
    // The second plain goal and each edited goal have no partner. One earlier CIL goal remains.
    string[] currentOnly = [after[2], .. after[4..]];
    var expected = JsonSerializer.SerializeToNode(new
    {
        earlierObserved = true, currentObserved = true,
        matched = new[]
        {
            new { earlierId = before[1], currentId = after[0] },
            new { earlierId = before[0], currentId = after[1] },
            new { earlierId = before[2], currentId = after[3] }
        },
        earlierOnly = before[3..], currentOnly
    });
    var selected = InspectGoals(current, "--id", after[3], "--compare", earlier);
    var action = selected["obligations"]![0]!;
    if (!JsonNode.DeepEquals(result["diagnostics"], revised["failures"]) ||
        !JsonNode.DeepEquals(selected["diagnostics"], revised["failures"]) ||
        action["nextAction"]?.GetValue<string>() != "review-diagnostics" ||
        !JsonNode.DeepEquals(action["diagnostics"], new JsonArray(1)))
        throw new InvalidOperationException("Malformed evidence hid a diagnostic or suggested a missing fact.");
    if (!JsonNode.DeepEquals(result["goalComparison"], expected) ||
        !JsonNode.DeepEquals(selected["goalComparison"], expected))
        throw new InvalidOperationException("Mispaired goals across revisions: " + result["goalComparison"]);
    if (!GoalIds(selected).SequenceEqual([after[3]]) ||
        Execute([.. cli, "obligations", current, "--compare", earlier, "--id", before[0]]).Code == 0)
        throw new InvalidOperationException("Comparison changed the current goal selection or accepted an old ID.");
    CheckInspectionServer(current, earlier, after[3], result, selected);
    CheckUnavailableGoals(earlier, before);
    CheckGoalEvidence();
    Console.WriteLine("PASS saved goal comparison preserves duplicates, locations and unavailable observations");
}

void CheckGoalEvidence()
{
    var report = GoalReport();
    var goal = report["goals"]![1]!;
    goal["kind"] = "unsolved";
    var source = new { file = "Proof.lean", line = 18, column = 2 };
    JsonNode Failure(string kind) => JsonSerializer.SerializeToNode(new { kind, source })!;
    report["failures"] = new JsonArray(Failure(FailureReports.ResourceLimit));
    var limited = InspectGoals(SaveGoalReport("limited", report));
    var obligations = limited["obligations"]!;
    if (obligations[1]?["nextAction"]?.GetValue<string>() != "review-resource-limit" ||
        obligations[0]?["nextAction"]?.GetValue<string>() != "fill-hole")
        throw new InvalidOperationException("A resource limit was dropped or attributed to an unrelated goal.");
    report["failures"]!.AsArray().Add(Failure(FailureReports.UnsupportedExtraction));
    var ambiguous = InspectGoals(SaveGoalReport("ambiguous", report));
    var linked = ambiguous["obligations"]![1]!;
    if (ambiguous["observation"]?.GetValue<string>() != "unsupported" ||
        linked["nextAction"]?.GetValue<string>() != "review-diagnostics" ||
        !JsonNode.DeepEquals(linked["diagnostics"], new JsonArray(0, 1)))
        throw new InvalidOperationException("Several diagnostics at one goal were reduced to a single cause.");
    report["failures"]!.AsArray().RemoveAt(0);
    var unsupported = InspectGoals(SaveGoalReport("unsupported", report));
    if (unsupported["obligations"]?[1]?["nextAction"]?.GetValue<string>() != "review-unsupported")
        throw new InvalidOperationException("An unsupported operation was treated as a proof obligation.");
}

void CheckUnavailableGoals(string earlier, string[] before)
{
    var invalid = GoalReport();
    invalid["goals"]![1]!["line"] = 0;
    var pathWithInvalidGoal = SaveGoalReport("invalid-position", invalid);
    var rejected = Execute([.. cli, "obligations", pathWithInvalidGoal, "--id", before[0]]);
    if (rejected.Code == 0 || !rejected.Output.Contains("An open goal requires its proof position"))
        throw new InvalidOperationException("Inspection accepted an invalid goal position: " + rejected.Output);
    var report = GoalReport();
    report["goals"] = new JsonArray();
    var empty = SaveGoalReport("empty", report);
    var none = InspectGoals(empty, "--compare", earlier);
    if (none["observation"]?.GetValue<string>() != "inconclusive" ||
        !JsonNode.DeepEquals(none["goalComparison"], JsonSerializer.SerializeToNode(new
        {
            earlierObserved = true, currentObserved = true, matched = Array.Empty<object>(),
            earlierOnly = before, currentOnly = Array.Empty<string>()
        })))
        throw new InvalidOperationException("An empty observation lost the earlier IDs or implied success.");
    report["goals"] = null;
    var missing = SaveGoalReport("missing", report);
    report.Remove("goals");
    var omitted = SaveGoalReport("omitted", report);
    foreach (var (first, last) in new[] { (earlier, missing), (omitted, earlier), (missing, omitted) })
    {
        var unknown = InspectGoals(last, "--compare", first);
        if (!JsonNode.DeepEquals(unknown["goalComparison"], new JsonObject
            {
                ["earlierObserved"] = first == earlier, ["currentObserved"] = last == earlier,
                ["matched"] = null, ["earlierOnly"] = null, ["currentOnly"] = null
            }))
            throw new InvalidOperationException("A missing goal observation was treated as an empty list.");
    }
    var other = report.DeepClone();
    other["theorem"] = "Other.correct";
    report["method"]!["entry"] = "Other::Run()";
    foreach (var path in new[] { SaveGoalReport("theorem", other), SaveGoalReport("method", report) })
        if (Execute([.. cli, "obligations", earlier, "--compare", path]).Code == 0)
            throw new InvalidOperationException("Compared incompatible reports: " + path);
}

void CheckInspectionServer(string current, string earlier, string id, JsonObject listedGoals, JsonObject selected)
{
    var start = new System.Diagnostics.ProcessStartInfo(cli[0])
    {
        UseShellExecute = false, CreateNoWindow = true, RedirectStandardInput = true,
        RedirectStandardOutput = true, RedirectStandardError = true
    };
    foreach (var arg in cli.Skip(1).Concat(["obligations", current, "--compare", earlier, "--mcp"]))
        start.ArgumentList.Add(arg);
    using var server = System.Diagnostics.Process.Start(start)!;
    var errorText = server.StandardError.ReadToEndAsync();
    server.StandardInput.AutoFlush = true;
    JsonNode Request(int id, string method, object parameters)
    {
        server.StandardInput.WriteLine(JsonSerializer.Serialize(new
            { jsonrpc = "2.0", id, method, @params = parameters }));
        var line = server.StandardOutput.ReadLineAsync().WaitAsync(TimeSpan.FromSeconds(30)).GetAwaiter().GetResult();
        if (line is null || JsonNode.Parse(line) is not { } reply || reply["id"]?.GetValue<int>() != id)
            throw new InvalidOperationException("Missing or misidentified inspection response " + id);
        return reply;
    }
    var initialized = Request(1, "initialize", new
    {
        protocolVersion = "2025-11-25", capabilities = new { }, clientInfo = new { name = "fixture", version = "1" }
    });
    server.StandardInput.WriteLine("""{"jsonrpc":"2.0","method":"notifications/initialized"}""");
    var tools = Request(2, "tools/list", new { });
    var listed = Request(3, "tools/call", new { name = "list_obligations" });
    var lookup = new { name = "inspect_obligation", arguments = new { id } };
    var found = Request(4, "tools/call", lookup);
    var refused = Request(5, "tools/call", new { name = "list_obligations", arguments = new { path = earlier } });
    // Replace the selected report only after the server answered for the original revision.
    File.Copy(earlier, current, overwrite: true);
    var stale = Request(6, "tools/call", lookup);
    var changed = Request(7, "tools/call", new { name = "list_obligations" });
    server.StandardInput.Close();
    if (!server.WaitForExit(30000))
    {
        server.Kill(entireProcessTree: true);
        throw new InvalidOperationException("The inspection server did not stop at EOF.");
    }
    var replacement = InspectGoals(current, "--compare", earlier);
    static bool Agrees(JsonNode reply, JsonObject expected) =>
        reply["result"]?["isError"]?.GetValue<bool>() == false &&
        JsonNode.DeepEquals(reply["result"]?["structuredContent"], expected) &&
        reply["result"]?["content"]?[0]?["text"]?.GetValue<string>() is { } text &&
        JsonNode.DeepEquals(JsonNode.Parse(text), expected);
    if (server.ExitCode != 0 || initialized["result"]?["protocolVersion"]?.GetValue<string>() != "2025-11-25" ||
        tools["result"]?["tools"] is not JsonArray { Count: 2 } ||
        !Agrees(listed, listedGoals) || !Agrees(found, selected) || !Agrees(changed, replacement) ||
        refused["error"]?["code"]?.GetValue<int>() != -32602 ||
        stale["result"]?["isError"]?.GetValue<bool>() != true)
        throw new InvalidOperationException("Inspection transport disagrees with the CLI: " + errorText.Result);
    Console.WriteLine("PASS MCP and CLI compare the same observations and refuse stale ids or supplied paths");
}

var overwrite = Execute([.. cli, "new-proof", outlined, addOutline]);
if (overwrite.Code == 0 || !overwrite.Stderr.Contains("already exists; new-proof never overwrites a proof") ||
    File.ReadAllText(addOutline) != outlineText)
    throw new InvalidOperationException("new-proof replaced an existing file: " + overwrite.Output);
var packet = Path.Combine(outlines, "Packet");
Run([.. cli, "extract", demoAssembly, "Arguments::Struct(Examples.Packet)", packet]);
var packetOutline = Path.Combine(outlines, "PacketProof.lean");
var packetOutlined = Execute([.. cli, "new-proof", packet, packetOutline]);
if (packetOutlined.Code != 0 || !File.ReadAllText(packetOutline).Contains("Vector (BitVec 8) 12") ||
    !packetOutlined.Stdout.Contains("0 paths not outlined"))
    throw new InvalidOperationException("new-proof did not bind a struct parameter: " + packetOutlined.Output);
File.AppendAllText(Path.Combine(outlined, "Extracted.lean"), "\n-- edited\n");
var staleOutline = Path.Combine(outlines, "StaleProof.lean");
var staleOutlined = Execute([.. cli, "new-proof", outlined, staleOutline]);
if (staleOutlined.Code == 0 || File.Exists(staleOutline) ||
    !staleOutlined.Stderr.Contains("Stage: extraction integrity"))
    throw new InvalidOperationException("new-proof outlined a stale extraction: " + staleOutlined.Output);
Console.WriteLine("PASS CLI new-proof outline is refused until filled and never overwrites or guesses");

// Consumers pin the framework from this report, so it must name the commit the tool was built from.
var version = Execute([.. cli, "--version"]);
var head = Execute(["git", "-C", Root, "rev-parse", "HEAD"]).Stdout.Trim();
if (version.Code != 0 || !version.Stdout.Contains($"LeanCIL revision: {head}") ||
    !version.Stdout.Contains($"rev = \"{head}\"") ||
    !version.Stdout.Contains("Lean toolchain: " + File.ReadAllText(At("lean-toolchain")).Trim()))
    throw new InvalidOperationException("Version report does not name the built revision: " + version.Output);
Console.WriteLine("PASS CLI version names the framework revision and toolchain");

// Every command's usage string is shared by --help and its argument errors, and lists every option its parser accepts.
{
    var help = Exited(Execute([.. cli, "--help"]), 0);
    var helpByCommand = new Dictionary<string, List<string>>(StringComparer.Ordinal);
    string? currentCommand = null;
    foreach (var raw in help.Stdout.ReplaceLineEndings("\n").Split('\n'))
    {
        var trimmed = raw.Trim();
        if (trimmed.Length == 0) continue;
        var text = trimmed.StartsWith("Usage: ", StringComparison.Ordinal) ? trimmed["Usage: ".Length..] : trimmed;
        if (text.StartsWith("leancil ", StringComparison.Ordinal))
        {
            currentCommand = text.Split(' ')[1];
            if (!helpByCommand.TryGetValue(currentCommand, out var lines))
                helpByCommand[currentCommand] = lines = [];
            lines.Add(text);
        }
        else if (currentCommand is not null)
        {
            helpByCommand[currentCommand][^1] += " " + text;
        }
    }
    string HelpText(string command) => string.Join("\n", helpByCommand[command]);
    foreach (var command in new[] { "blockers", "templates", "lint-exceptions", "export-contracts", "workspace",
        "new-proof", "verify", "obligations", "verify-batch", "gates", "bindings", "audit-library", "resolve-imports" })
    {
        var error = Exited(Execute([.. cli, command]), 1);
        foreach (var line in helpByCommand[command])
            if (!error.Stderr.Contains(line.Split(" List every")[0], StringComparison.Ordinal))
                throw new InvalidOperationException(
                    $"Bad-argument usage for `{command}` drifted from `--help`:\n  help: {line}\n" +
                    $"  stderr: {error.Stderr}");
    }
    string SourceSlice(string path, string startMarker, string? endMarker = null)
    {
        var text = File.ReadAllText(At(path)).ReplaceLineEndings("\n");
        var start = text.IndexOf(startMarker, StringComparison.Ordinal);
        if (start < 0) throw new InvalidOperationException($"Missing parser marker `{startMarker}` in {path}");
        if (endMarker is not null)
        {
            var end = text.IndexOf(endMarker, start, StringComparison.Ordinal);
            if (end < 0) throw new InvalidOperationException($"Missing parser end `{endMarker}` in {path}");
            return text[start..end];
        }
        var brace = text.IndexOf('{', start);
        var depth = 0;
        for (var i = brace; i < text.Length; i++)
        {
            if (text[i] == '{') depth++;
            else if (text[i] == '}' && --depth == 0) return text[brace..(i + 1)];
        }
        throw new InvalidOperationException($"Unclosed parser block `{startMarker}` in {path}");
    }
    static string[] MissingUsageOptions(string helpText, string parserSource, params string[] excluded)
    {
        var documented = HelpOption.Matches(helpText).Select(m => m.Value)
            .ToHashSet(StringComparer.Ordinal);
        return [.. ParserOption.Matches(parserSource).Select(m => m.Groups[1].Value)
            .Distinct(StringComparer.Ordinal).Except(excluded, StringComparer.Ordinal)
            .Where(option => !documented.Contains(option)).Order(StringComparer.Ordinal)];
    }
    var importNames = SourceSlice("Extractor/ImportOptions.cs", "internal static bool Names(", "internal void Add(");
    var extractCheckLoop = SourceSlice("Extractor/Program.cs",
        "for (var index = 1; index < args.Length; index++)", "var recordedCheck =");
    // Only extract selects effects. Both check and verify replay the recorded selection.
    string[] effectOptions = ["--external-effects", "--assume-interface-effect"];
    var batchOptions = SourceSlice("Extractor/ProofVerification.cs", "static BatchOptions ParseBatchOptions(");
    var parsers = new (string Command, string Source, string[] Excluded)[]
    {
        ("templates", SourceSlice("Extractor/TemplateEmitter.cs", "static Options Parse("), []),
        ("lint-exceptions", SourceSlice("Extractor/ExceptionLint.cs", "internal static int Run(",
            "string output ="), []),
        ("extract", extractCheckLoop + "\n" + importNames, ["--assembly-path", "--format"]),
        ("check", extractCheckLoop + "\n" + importNames, ["--reference", .. effectOptions]),
        ("export-contracts", SourceSlice("scripts/Consumer/ContractExport.cs",
            "internal static void ExportContracts(", "ContractExportManifest manifest ="), []),
        ("workspace", SourceSlice("scripts/Consumer/ProofWorkspace.cs",
            "internal static void CreateProofWorkspace(") +
            SourceSlice("scripts/Consumer/ProofWorkspace.cs", "static WorkspaceSettings ParseWorkspaceSettings(",
                "var root =") +
            SourceSlice("scripts/Consumer/ProofWorkspace.cs", "static void RemoveEditorSelection(",
                "var root ="), []),
        ("watch", SourceSlice("scripts/Consumer/ProofWatch.cs", "static WatchSettings ParseWatchSettings("), []),
        ("blockers", SourceSlice("Extractor/Blockers.cs", "internal static int Run(",
            "if (assemblyPath is null || manifestPath is null)") + "\n" + importNames, ["--assume-contracts"]),
        ("new-proof", SourceSlice("Extractor/ProofOutline.cs", "internal static void Run(", "var directory ="), []),
        ("verify", SourceSlice("Extractor/ProofVerification.cs", "internal static void VerifyArtifacts(",
            "Exception Rejected("), []),
        ("obligations", SourceSlice("Extractor/ProofInspection.cs", "internal static int Run("), []),
        ("verify-batch", batchOptions, []),
        ("gates", SourceSlice("Extractor/ProofGates.cs", "static GateOptions ParseGateOptions(") + "\n" +
            batchOptions, ["--dependencies"]),
        ("bindings", SourceSlice("Extractor/ProofBindingCatalog.cs", "internal static int RunBindings(",
            "var catalog ="), []),
        ("audit-library", SourceSlice("scripts/Checking/LibraryAudit.cs", "internal static int AuditLibrary(",
            "using Program verification ="), []),
        ("resolve-imports", SourceSlice("Extractor/ImportResolver.cs", "static readonly string[] Options =",
            "if (libraries.Count == 0)"), [])
    };
    foreach (var (command, source, excluded) in parsers)
    {
        var missing = MissingUsageOptions(HelpText(command), source, excluded);
        if (missing.Length != 0)
            throw new InvalidOperationException(
                $"`leancil --help` for `{command}` omits accepted options: {string.Join(", ", missing)}");
    }
    // Gates only forward options accepted by their own parser.
    var gateOption = Execute([.. cli, "gates", batchManifest, "--dependencies"]);
    if (gateOption.Code == 0 || !gateOption.Output.Contains("Unknown or duplicate option: --dependencies") ||
        HelpText("gates").Contains("--dependencies", StringComparison.Ordinal))
        throw new InvalidOperationException("Only verify and verify-batch should accept --dependencies.");
    var checkOption = Execute([.. cli, "verify-batch", batchManifest, "--check", "--dependencies"]);
    if (checkOption.Code == 0 || !checkOption.Output.Contains("--dependencies requires a verified proof"))
        throw new InvalidOperationException("A compile-only batch cannot report proof dependencies.");
    foreach (var option in effectOptions)
        if (!HelpText("extract").Contains(option, StringComparison.Ordinal) ||
            HelpText("check").Contains(option, StringComparison.Ordinal) ||
            HelpText("verify").Contains(option, StringComparison.Ordinal))
            throw new InvalidOperationException($"Only extract should advertise {option}.");
    if (!HelpText("check").Contains("leancil check assembly.dll ", StringComparison.Ordinal))
        throw new InvalidOperationException("`leancil --help` omits the positional re-extraction form of `check`.");
    if (!MissingUsageOptions(HelpText("gates"), "case \"--undocumented\": break;")
            .SequenceEqual(["--undocumented"]))
        throw new InvalidOperationException("Option coverage check did not catch an undocumented parser option.");
    Console.WriteLine("PASS CLI --help matches every command usage string and every parser option");
}

// Optional development-pack verification (run with --pack); skipped on default PR runs.
if (args.Contains("--pack", StringComparer.Ordinal))
{
    var packages = Path.Combine(output, "packages");
    var packBuild = Path.Combine(output, "pack-build");
    foreach (var directory in new[] { packages, packBuild })
        if (Directory.Exists(directory)) Directory.Delete(directory, true);
    // Later suites of the same job run the extractor this one found, so the pack builds into its own directories.
    var bin = Path.Combine(packBuild, "bin");
    var publish = Path.Combine(packBuild, "publish");
    var relative = Path.Combine("StrictBinding", "PlatformEnums.lean");
    var source = At(relative);
    var expected = Sha(source);

    // Build and publish must refresh changed proof sources even when file sizes and timestamps match.
    string SeedStaleSource(string directory)
    {
        var path = Path.Combine(directory, "verification", relative);
        Directory.CreateDirectory(Path.GetDirectoryName(path)!);
        var bytes = File.ReadAllBytes(source);
        bytes[0] ^= 1;
        File.WriteAllBytes(path, bytes);
        File.SetLastWriteTimeUtc(path, File.GetLastWriteTimeUtc(source));
        return path;
    }

    var builtSource = SeedStaleSource(bin);
    var publishedSource = SeedStaleSource(publish);
    var sharedExtractor = Sha(ExtractorPath);
    Run(["dotnet", "pack", At("Extractor"), "-c", "Release", "-o", packages,
        $"-p:OutputPath={bin}/", $"-p:PublishDir={publish}/",
        $"-p:IntermediateOutputPath={Path.Combine(packBuild, "obj")}/"], progress: "CLI development pack");
    if (Sha(builtSource) != expected || Sha(publishedSource) != expected)
        throw new InvalidOperationException("The built or published CLI retained the previous strict binding source.");
    if (Sha(ExtractorPath) != sharedExtractor)
        throw new InvalidOperationException("The development pack rebuilt the shared extractor at " + ExtractorPath);
    var package = Directory.GetFiles(packages, "Nethermind.LeanCIL.*.nupkg").Single();
    var packageVersion = Path.GetFileNameWithoutExtension(package)["Nethermind.LeanCIL.".Length..];
    var unpacked = Path.Combine(packages, "unpacked");
    System.IO.Compression.ZipFile.ExtractToDirectory(package, unpacked);
    if (Sha(Path.Combine(unpacked, "tools/net11.0/any/verification", relative)) != expected)
        throw new InvalidOperationException("The packed CLI contains a different strict binding source.");
    var packedVersion = Execute(["dotnet", Path.Combine(unpacked, "tools/net11.0/any/Nethermind.LeanCIL.dll"),
        "--version"]);
    var reported = packedVersion.Stdout.ReplaceLineEndings("\n").Split('\n')[0];
    if (packedVersion.Code != 0 || !packageVersion.Contains("-dev.") || reported != "leancil " + packageVersion)
        throw new InvalidOperationException(
            $"A development pack of {packageVersion} reports another version: " + packedVersion.Output);
    Console.WriteLine("PASS CLI version of a development pack is the package version");
}

if (args.Length == 0)
    Run(["dotnet", "run", "--file", At("Tests/CliImportedKernelAudit.cs")],
        streamOutput: true, progress: "CLI imported helper kernel audit");

// A run that exited otherwise has not written the report the caller reads next, so its own output is what
// the failure must carry.
static (int Code, string Output, string Stdout, string Stderr) Exited(
    (int Code, string Output, string Stdout, string Stderr) run, int code) =>
    run.Code == code ? run
        : throw new InvalidOperationException($"Expected exit code {code}, got {run.Code}: " + run.Output);

static string? FailureOf(Action action)
{
    try { action(); return null; }
    catch (InvalidOperationException error) { return error.Message; }
}

// A golden report pins every field a tool reads; paths and hashes vary by machine and are named instead.
static void RequireReport((int Code, string Output, string Stdout, string Stderr) run, int code, string golden,
    params (string Path, string Name)[] paths)
{
    var report = JsonNode.Parse(run.Stdout) as JsonObject;
    if (run.Code != code || WithoutStageProgress(run.Stderr).Length != 0 || report?["schema"]?.GetValue<int>() != 2)
        throw new InvalidOperationException($"verify --format json did not exit {code} with one report: " + run.Output);
    var actual = Normalized(report, paths)!.ToJsonString(new JsonSerializerOptions
    {
        WriteIndented = true, Encoder = JavaScriptEncoder.UnsafeRelaxedJsonEscaping
    }).ReplaceLineEndings("\n") + "\n";
    var expected = At("Tests/CliReports/" + golden);
    if (File.Exists(expected) && File.ReadAllText(expected).ReplaceLineEndings("\n") == actual) return;
    var written = At("artifacts/CliReports/" + golden);
    Directory.CreateDirectory(Path.GetDirectoryName(written)!);
    File.WriteAllText(written, actual);
    throw new InvalidOperationException($"verify --format json differs from Tests/CliReports/{golden}; see {written}");
}

static JsonNode? Normalized(JsonNode? node, (string Path, string Name)[] paths) => node switch
{
    JsonObject entries => new JsonObject(entries.Select(entry =>
        KeyValuePair.Create(entry.Key, Normalized(entry.Value, paths)))),
    JsonArray items => new JsonArray([.. items.Select(item => Normalized(item, paths))]),
    JsonValue value when value.TryGetValue<string>(out var text) => JsonValue.Create(Named(text, paths)),
    _ => node?.DeepClone()
};

static string Named(string text, (string Path, string Name)[] paths) =>
    // A longer path first, since a proof inside the output directory starts with the output's path.
    DigestInText.Replace(paths.Select(path => (Full: Path.GetFullPath(path.Path), path.Name))
        .OrderByDescending(path => path.Full.Length).Aggregate(text, (current, path) =>
            current.Replace(path.Full, path.Name).Replace(path.Full.Replace('\\', '/'), path.Name)), "<sha256>");

// A test edit that no longer applies would test the unedited proof.
static string Edited(string text, string original, string replacement) =>
    text.Contains(original, StringComparison.Ordinal) ? text.Replace(original, replacement)
        : throw new InvalidOperationException("The proof no longer contains: " + original);

// Editors, terminals and problem matchers follow a diagnostic's path, so a failed proof must cite the file the
// developer edits, never the deleted workspace copy, and print each Lean error once.
static void RequireSourceLocations(string stderr, string location)
{
    var text = stderr.ReplaceLineEndings("\n");
    var headers = text.Split('\n').Where(line => line.StartsWith("  ", StringComparison.Ordinal) &&
        !line.StartsWith("   ", StringComparison.Ordinal) && line.Contains(".lean:", StringComparison.Ordinal) &&
        !line.Contains(": info:", StringComparison.Ordinal)).ToArray();
    if (!text.Contains("Lean errors (", StringComparison.Ordinal) || headers.Length == 0 ||
        !headers.Any(header => header.TrimStart().StartsWith(location, StringComparison.Ordinal)) ||
        headers.Distinct().Count() != headers.Length ||
        TemporaryProofName.IsMatch(text) ||
        text.Contains("LeanCILProof", StringComparison.Ordinal) ||
        text.Contains("leancil-consumer-", StringComparison.Ordinal) ||
        text.Contains(Path.GetTempPath().TrimEnd(Path.DirectorySeparatorChar), StringComparison.OrdinalIgnoreCase) ||
        text.Contains("Command failed", StringComparison.Ordinal))
        throw new InvalidOperationException(
            $"A failed proof did not cite {location} once, or named a temporary copy:\n{stderr}");
}

partial class Program
{
    [GeneratedRegex(@"^    Examples/Proofs/Add\.lean:\d+:\d+: failing tactic$", RegexOptions.Multiline)]
    private static partial Regex RejectedAddGoal { get; }

    [GeneratedRegex(@"(?<=:= |=> |^\s+)sorry\b", RegexOptions.Multiline)]
    private static partial Regex OutlineGoalHole { get; }

    [GeneratedRegex(@"^    \S*AddProof\.lean:(\d+):(\d+): sorry$", RegexOptions.Multiline)]
    private static partial Regex ReportedAddGoal { get; }

    [GeneratedRegex(@"--[a-z][a-z0-9-]*")]
    private static partial Regex HelpOption { get; }

    [GeneratedRegex(@"""(--[a-z][a-z0-9-]*)""")]
    private static partial Regex ParserOption { get; }

    [GeneratedRegex(@"\b[0-9a-f]{64}\b")]
    private static partial Regex DigestInText { get; }

    [GeneratedRegex(@"proof-[0-9a-f]{32}")]
    private static partial Regex TemporaryProofName { get; }
}
