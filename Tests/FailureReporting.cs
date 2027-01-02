#!/usr/bin/env dotnet
#:property PublishAot=false
#:include ../scripts/Verification/Verification.cs
#:include ../scripts/Checking/DeepChecks.cs
#:include ../scripts/Checking/FailureReports.cs
#:include ../scripts/Checking/LeanDiagnostics.cs
#:include ../scripts/Checking/BindingImage.cs
#:include ../scripts/Checking/DeepCheckInputs.cs

using System.Text.Json;

// failed.json classifies each failure, points at the obligation in the user's file and never
// reports an unproved goal as a disproved contract; only a verified counterexample (`contract.Refuted ...`)
// is, and a theorem stating `Not (contract.Holds ...)` from a run the model does not cover is refused.
var cli = new[] { "dotnet", ExtractorPath };
var root = Path.GetFullPath(At("artifacts/FailureReporting"));
var package = Path.Combine(root, "Package");
Directory.CreateDirectory(Path.Combine(package, "Client"));
Directory.CreateDirectory(Path.Combine(package, "Proofs"));
const string Selector = "Calls::Root(ulong&,ulong&)";
const string RootSignature = "System.Void Contracts.Calls::Root(System.UInt64&,System.UInt64&)";
const string MixSignature = "System.UInt64 Contracts.Calls::Mix(System.UInt64,System.UInt64)";

static string Calls(string helpers) => "namespace Contracts; public static class Calls { " + helpers +
    "public static void Root(ref ulong r, in ulong b) { AddTo(in r, in b, out r); r = Mix(r, b); } }";

string Build(string name, string code, string assembly = "Contracts", string references = "")
{
    var source = Path.Combine(root, name);
    Directory.CreateDirectory(source);
    var project = Path.Combine(source, assembly + ".csproj");
    File.WriteAllText(project, $"""
    <Project Sdk="Microsoft.NET.Sdk"><PropertyGroup><TargetFramework>net11.0</TargetFramework>
    <Optimize>true</Optimize></PropertyGroup><ItemGroup>{references}</ItemGroup></Project>
    """);
    File.WriteAllText(Path.Combine(source, assembly + ".cs"), code);
    Run(["dotnet", "build", project, "-c", "Release"]);
    return Path.Combine(source, "bin", assembly + ".dll");
}
// Mix is off by one; AddTo is correct unless `res` aliases `b`, which the contract permits.
const string ArithmeticHelpers =
    "public static ulong Mix(ulong x, ulong y) => x * 3 + y + 1; " +
    "public static void AddTo(in ulong a, in ulong b, out ulong res) => res = a + b; ";
var arithmetic = Build("Arithmetic", Calls(ArithmeticHelpers));
var aliasing = Build("Aliasing", Calls(
    "public static ulong Mix(ulong x, ulong y) => x * 3 + y; " +
    "public static void AddTo(in ulong a, in ulong b, out ulong res) { res = a; res += b; } "));

const string Contracts = """
import Extracted
import CIL.MethodIdentity
import CIL.Safety.MethodContract
import CIL.Safety.WordMemory
import CIL.Safety.WordFootprint

open CIL.Safety
namespace Client

bind_method root rootBody := "System.Void Contracts.Calls::Root(System.UInt64&,System.UInt64&)"
bind_callee mix mixBody := "System.UInt64 Contracts.Calls::Mix(System.UInt64,System.UInt64)" from rootBody
bind_callee addTo addBody := "System.Void Contracts.Calls::AddTo(System.UInt64&,System.UInt64&,System.UInt64&)" from rootBody

def mixContract : MethodContract (CIL.W64 × CIL.W64) CIL.W64 where
  args input := [.scalar (.i64 input.1), .scalar (.i64 input.2)]
  results v := [.scalar (.i64 v)]
  pre _ _ := True
  footprint _ := []
  post input _ _ v := v = input.1 * 3 + input.2

structure AddInput where
  a : Reference
  b : Reference
  res : Reference
  x : CIL.W64
  y : CIL.W64

/-- `res` may overlap either input arbitrarily. -/
def addContract : MethodContract AddInput where
  args input := [.reference (.address input.a), .reference (.address input.b), .reference (.address input.res)]
  pre input m := read m input.a 8 1 = .ok (numberBytes input.x.toNat 8) ∧
    read m input.b 8 1 = .ok (numberBytes input.y.toNat 8) ∧ access m input.res 8 1 true = .ok ()
  footprint input := [(input.res, 8)]
  post input _ final values := values = [] ∧ read final input.res 8 1 = .ok (numberBytes (input.x + input.y).toNat 8)

end Client
""";
const string Header = "import Client.Contracts\n\nopen CIL.Safety Client\nnamespace ExampleProof\n\n";
const string MixHolds = """
theorem correctness : mixContract.Holds Extracted.program mix := by
  rintro ⟨x, y⟩ m -
  dsimp only [mixContract]
  refine MethodContract.Holds.intro (c := mixContract) (input := (x, y))
    m.enterActivation (x * 3 + y) ?_ (Confined.enterActivation _ m) rfl
  dsimp only [mixContract]
  cil_checked_steps
""";
const string AddHolds = """
theorem correctness : addContract.Holds Extracted.program addTo := by
  rintro ⟨a, b, res, x, y⟩ m ⟨readA, readB, writable⟩
  dsimp only [addContract] at *
  obtain ⟨stored, wrote, sumStored, readback⟩ :=
    store_word64 (memory := m.enterActivation) (x + y) writable
  have store := sumStored
  have fa := access_reference_valid _ _ _ _ _ (read_access readA)
  have fb := access_reference_valid _ _ _ _ _ (read_access readB)
  have fr := access_reference_valid _ _ _ _ _ writable
  have la := load_word64_of_read readA
  have lb := load_word64_of_read readB
  refine MethodContract.Holds.intro (c := addContract) (input := ⟨a, b, res, x, y⟩)
    stored [] ?_ ((Confined.enterActivation _ m).trans
      (Confined.write wrote (by simp [addContract, numberBytes]))) ⟨rfl, readback⟩
  dsimp only [addContract]
  cil_checked_steps [checkedValue, numericValue, formValue, checkedAt, instruction, memoryInstruction,
    observerCount, unspecifiedOperands, Value.hasUnspecified, CIL.Value.hasUnspecified,
    fa, fb, fr, la, lb, store, Except.mapError, Bind.bind, Except.bind, Pure.pure, Except.pure]
""";
const string Refutation = """
def empty : Memory := { allocations := fun _ => none, cells := fun _ _ => ⟨0, false⟩, views := [], nextIdentity := 0 }

/-- This build returns `Mix(0, 0) = 1`; the contract requires `0 * 3 + 0`. -/
theorem correctness : mixContract.Refuted Extracted.program mix :=
  .of_return (input := (0, 0)) (initial := empty) trivial
    (rfl : invoke Extracted.program 16 mix (mixContract.args (0, 0)) empty = .ok _)
    (by rintro ⟨-, out, encoded, wrong⟩; simp only [mixContract] at encoded wrong; subst wrong; simp at encoded)
""";
File.WriteAllText(Path.Combine(package, "Client", "Contracts.lean"), Contracts);
string Proof(string name, string body)
{
    var path = Path.Combine(package, "Proofs", name + ".lean");
    File.WriteAllText(path, Header + body + "\nend ExampleProof\n");
    return path;
}
var unsolved = Proof("Unsolved", MixHolds);
var heartbeat = Proof("Heartbeat", "set_option maxHeartbeats 1 in\n" + AddHolds);
var refuted = Proof("Refuted", Refutation);
var added = Proof("Added", AddHolds);
// 1-based lines of the theorem, as Lean reports them.
(int First, int Last) Lines(string proof)
{
    var lines = File.ReadAllLines(proof);
    return (Array.FindIndex(lines, line => line.StartsWith("theorem correctness", StringComparison.Ordinal) ||
            line.StartsWith("set_option maxHeartbeats", StringComparison.Ordinal)) + 1,
        Array.FindLastIndex(lines, line => line.Length > 0 && line != "end ExampleProof") + 1);
}

var revision = Run(["git", "rev-parse", "HEAD"], Root).Trim();
File.WriteAllText(Path.Combine(package, "lakefile.toml"),
    $"name = \"failures\"\n[[require]]\nname = \"leancil\"\ngit = {JsonSerializer.Serialize(Root.Replace('\\', '/'))}\nrev = \"{revision}\"\n[[lean_lib]]\nname = \"Client\"\n");
File.Copy(At("lean-toolchain"), Path.Combine(package, "lean-toolchain"), true);
Run(["lake", "update"], package);

string Extraction(string name, string assembly)
{
    var output = Path.Combine(root, "Out", name);
    Run([.. cli, "extract", assembly, Selector, output]);
    return output;
}
var outputs = new Dictionary<string, string>
{
    ["Unsolved"] = Extraction("Unsolved", arithmetic),
    ["Heartbeat"] = Extraction("Heartbeat", arithmetic),
    ["Refuted"] = Extraction("Refuted", arithmetic),
    ["Added"] = Extraction("Added", arithmetic),
    ["Aliased"] = Extraction("Aliased", aliasing)
};
// Extracted from one build, then the DLL is replaced by another build with the same methods.
var staleAssembly = Path.Combine(root, "Stale", "Contracts.dll");
Directory.CreateDirectory(Path.GetDirectoryName(staleAssembly)!);
File.Copy(aliasing, staleAssembly, true);
outputs["Stale"] = Extraction("Stale", staleAssembly);
var extractedSha = Sha(staleAssembly);
File.Copy(arithmetic, staleAssembly, true);
foreach (var name in new[] { "Short", "Outside" })
    outputs[name] = Directory.CreateDirectory(Path.Combine(root, "Out", name)).FullName;
// Stale results from an earlier run must be replaced, whichever way this one goes.
foreach (var output in outputs.Values)
{
    File.WriteAllText(Path.Combine(output, "verified.json"), "stale success");
    File.WriteAllText(Path.Combine(output, "failed.json"), "stale failure");
}

JsonElement Failure(string output) => JsonSerializer.Deserialize<JsonElement>(File.ReadAllText(Path.Combine(output, "failed.json")));
string? Text(JsonElement report, string name) => report.GetProperty(name).ValueKind == JsonValueKind.Null ? null : report.GetProperty(name).GetString();
int? Number(JsonElement report, string name) => report.GetProperty(name).ValueKind == JsonValueKind.Null ? null : report.GetProperty(name).GetInt32();
void Located(string name, JsonElement report, string kind, string proof, string? resource = null)
{
    var (first, last) = Lines(proof);
    var line = Number(report, "line");
    var obligations = report.GetProperty("diagnostics").EnumerateArray().ToArray();
    if (Text(report, "kind") != kind || Text(report, "resource") != resource || Text(report, "file") != proof ||
        line is not int at || at < first || at > last || Number(report, "column") is null ||
        obligations.Length == 0 || Text(obligations[0], "kind") != kind || Text(obligations[0], "file") != proof ||
        Text(obligations[0], "module") != "Proofs." + Path.GetFileNameWithoutExtension(proof) ||
        Text(report, "module") != "Proofs." + Path.GetFileNameWithoutExtension(proof) ||
        report.GetProperty("method").GetProperty("entry").GetString() != RootSignature ||
        !report.GetProperty("message").GetString()!.Contains(obligations[0].GetProperty("message").GetString()!, StringComparison.Ordinal))
        throw new InvalidOperationException($"Unexpected {name} failure report (expected {kind} in lines {first}-{last} of {proof}):\n{report}");
}
void Rerun(JsonElement report, string output, string proof, string? proofRoot)
{
    string[] expected = ["leancil", "verify", output, "--proof", proof, "--theorem", "ExampleProof.correctness",
        .. proofRoot is null ? Array.Empty<string>() : ["--proof-root", proofRoot]];
    if (!report.GetProperty("rerun").EnumerateArray().Select(item => item.GetString()).SequenceEqual(expected))
        throw new InvalidOperationException("Unexpected rerun command: " + report.GetProperty("rerun"));
}

string[] RetryRejected(string output)
{
    var rejected = Execute([.. cli, "verify", output, "--format", "json", "--unknown"]);
    var arguments = JsonSerializer.Deserialize<JsonElement>(rejected.Stdout);
    var retry = arguments.GetProperty("rerun").EnumerateArray().Skip(1).Select(arg => arg.GetString()!).ToArray();
    if (rejected.Code != 1 || Text(arguments, "stage") != "arguments" ||
        retry.Contains("--proof") || retry.Contains("--theorem") || retry.Contains("--proof-root"))
        throw new InvalidOperationException("Rejected options changed the implicit proof selection:\n" + arguments);
    return retry;
}

void CheckSavedSelection(string output, string settings)
{
    const string theorem = "ExampleProof.saved";
    var proof = Proof("Saved", AddHolds.Replace("theorem correctness", "theorem saved", StringComparison.Ordinal) +
        "\n#print axioms saved\n");
    Run([.. cli, "verify", output, "--proof", proof, "--proof-root", package, "--theorem", theorem]);
    var saved = File.ReadAllText(settings);
    var replay = Execute([.. cli, .. RetryRejected(output)]);
    var report = JsonSerializer.Deserialize<JsonElement>(replay.Stdout);
    if (replay.Code != 0 || Text(report, "result") != "verified" || Text(report, "theorem") != theorem ||
        Text(report, "proof") != proof || File.ReadAllText(settings) != saved)
        throw new InvalidOperationException("Rerun changed the saved proof or theorem:\n" + replay.Output);
    var absent = Path.Combine(package, "Proofs", "Absent.lean");
    string[] selection = ["--proof", absent, "--theorem", "ExampleProof.other", "--proof-root", package];
    var rejected = Execute([.. cli, "verify", output, "--format", "json", "--unknown", .. selection]);
    var arguments = JsonSerializer.Deserialize<JsonElement>(rejected.Stdout);
    var retry = arguments.GetProperty("rerun").EnumerateArray().Skip(1).Select(arg => arg.GetString()!).ToArray();
    if (rejected.Code != 1 || Text(arguments, "stage") != "arguments" ||
        !retry.SequenceEqual(["verify", output, .. selection, "--format", "json"]))
        throw new InvalidOperationException("Rejected options lost an explicit selection:\n" + arguments);
    var explicitRetry = Execute([.. cli, .. retry]);
    if (explicitRetry.Code != 1 || File.ReadAllText(settings) != saved ||
        Text(JsonSerializer.Deserialize<JsonElement>(explicitRetry.Stdout), "stage") != "proof selection")
        throw new InvalidOperationException("Rerun ignored a missing explicit proof:\n" + explicitRetry.Output);
    Console.WriteLine("PASS rerunning a rejected option preserves the saved proof, root and theorem");
}

void CheckDirectSelection(string existing)
{
    var missing = Path.Combine(root, "NoExtraction");
    var absent = Path.Combine(package, "Proofs", "Absent.lean");
    string Check(string output, string? proof, string stage, string kind, string reason)
    {
        string[] options = proof is null ? [] : ["--proof", proof, "--proof-root", package];
        string[] command = [.. cli, "verify", output, .. options];
        var run = Execute([.. command, "--format", "json"]);
        if (run.Code != 1 || string.IsNullOrWhiteSpace(run.Stdout) || Directory.Exists(missing))
            throw new InvalidOperationException("Expected a failure without creating an extraction:\n" + run.Output);
        var report = JsonSerializer.Deserialize<JsonElement>(run.Stdout);
        var diagnostic = report.GetProperty("failures").EnumerateArray().Single();
        var message = Text(diagnostic, "message")!;
        var expectedProof = proof ?? Path.Combine(output, "Proof.lean");
        if (Text(report, "result") != "failed" || Text(report, "stage") != stage ||
            Text(report, "output") != output || Text(report, "proof") != expectedProof ||
            Text(diagnostic, "kind") != kind || !message.StartsWith(reason, StringComparison.Ordinal))
            throw new InvalidOperationException("Unexpected direct verification failure:\n" + report);
        if (output == missing)
        {
            var rerun = report.GetProperty("rerun").EnumerateArray().Skip(1).Select(arg => arg.GetString()!);
            var repeated = Execute([.. cli, .. rerun]);
            if (repeated.Code != 1 || repeated.Stdout != run.Stdout || Directory.Exists(missing))
                throw new InvalidOperationException("Rerun changed the failure:\n" + repeated.Output);
            var plain = Execute(command);
            if (plain.Code != 1 || Directory.Exists(missing) ||
                !plain.Output.Contains("Invalid: " + message, StringComparison.Ordinal) ||
                !plain.Output.Contains("Stage: " + stage, StringComparison.Ordinal) ||
                proof is null && plain.Output.Contains("verification.json", StringComparison.Ordinal))
                throw new InvalidOperationException("Unexpected text diagnostic:\n" + plain.Output);
        }
        return message;
    }
    string MissingProof(string output) =>
        Check(output, absent, "proof selection", "invalid-request", "Proof file not found: ");
    void MissingExtraction(string? proof) =>
        Check(missing, proof, "extraction integrity", "stale-input", "Extraction directory not found: ");
    MissingExtraction(null);
    MissingExtraction(added);
    var replay = Execute([.. cli, .. RetryRejected(missing)]);
    if (replay.Code != 1 || Directory.Exists(missing) ||
        Text(JsonSerializer.Deserialize<JsonElement>(replay.Stdout), "stage") != "extraction integrity")
        throw new InvalidOperationException("Rerun lost the missing extraction:\n" + replay.Output);
    var expected = MissingProof(missing);

    var certificate = Path.Combine(existing, "verified.json");
    var messages = Path.Combine(existing, "proof-messages.txt");
    var settings = Path.Combine(existing, "verification.json");
    CheckSavedSelection(existing, settings);
    File.Delete(settings);
    File.WriteAllText(certificate, "stale success");
    File.WriteAllText(messages, "stale messages");
    File.WriteAllText(Path.Combine(existing, "failed.json"), "stale failure");
    if (MissingProof(existing) != expected || File.Exists(certificate) || File.Exists(messages) ||
        File.Exists(settings) || Text(Failure(existing), "message") != expected)
        throw new InvalidOperationException("Proof selection did not replace the extraction's stale reports.");
    Console.WriteLine("PASS verify reports the missing proof or extraction and removes stale certificates");
}

// A single verification outside a consumer package locates the obligation in the user's proof, not the temporary copy.
var single = Path.Combine(root, "Out", "Single");
Run([.. cli, "extract", arithmetic, Selector, single]);
CheckDirectSelection(single);
File.WriteAllText(Path.Combine(single, "verified.json"), "stale success");
var singleProof = Path.Combine(root, "Single.lean");
File.WriteAllText(singleProof, Contracts.Replace("namespace Client", "namespace ExampleProof").Replace("end Client", "") +
    "\nset_option maxHeartbeats 1 in\n" + AddHolds + "\nend ExampleProof\n");
var singleRun = Execute([.. cli, "verify", single, "--proof", singleProof]);
if (singleRun.Code != 1 || File.Exists(Path.Combine(single, "verified.json")))
    throw new InvalidOperationException("Expected the heartbeat limit to fail and remove the stale certificate:\n" + singleRun.Output);
var singleReport = Failure(single);
var singleLines = Lines(singleProof);
if (Text(singleReport, "kind") != "resource-limit" || Text(singleReport, "resource") != "heartbeats" || Text(singleReport, "module") != "Proof" ||
    Text(singleReport, "file") != singleProof || Number(singleReport, "line") is not int singleLine ||
    singleLine < singleLines.First || singleLine > singleLines.Last || Text(singleReport, "stage") != "proof checking")
    throw new InvalidOperationException("Unexpected single failure report:\n" + singleReport);
Rerun(singleReport, single, singleProof, null);
Console.WriteLine("PASS a single heartbeat limit is a resource limit located in the user's proof and removes the stale certificate");

// The proof holds, but a tactic it runs reads past the end of an array: Lean prints the panic, the tactic
// continues on a default value and Lean exits 0. No certificate may come of such a run.
const string PastEnd = """

open Lean Elab Tactic in
/-- Reads the second entry of an empty array, as a tactic that assumed a longer term would. -/
elab "read_past_end" : tactic => do
  let entries : Array Nat := #[]
  if entries[1]! == 7 then logInfo "seven"

""";
const string AddStatement = "theorem correctness : addContract.Holds Extracted.program addTo := by\n";
var panicking = Path.Combine(root, "Out", "Panicking");
Run([.. cli, "extract", arithmetic, Selector, panicking]);
File.WriteAllText(Path.Combine(panicking, "verified.json"), "stale success");
var panickingProof = Path.Combine(root, "Panicking.lean");
File.WriteAllText(panickingProof, Contracts.Replace("namespace Client", "namespace ExampleProof").Replace("end Client", "") +
    PastEnd + AddHolds.Replace(AddStatement, AddStatement + "  read_past_end\n") + "\nend ExampleProof\n");
var panickingRun = Execute([.. cli, "verify", panicking, "--proof", panickingProof]);
if (panickingRun.Code != 1 || File.Exists(Path.Combine(panicking, "verified.json")) ||
    !panickingRun.Output.Contains("Lean or a LeanCIL tactic reported an internal error.", StringComparison.Ordinal) ||
    !panickingRun.Output.Contains("Internal errors (1):", StringComparison.Ordinal))
    throw new InvalidOperationException("Expected a proof that panics while checking to fail without a certificate:\n" +
        panickingRun.Output);
var panickingReport = Failure(panicking);
var panicked = panickingReport.GetProperty("diagnostics").EnumerateArray().ToArray();
if (Text(panickingReport, "kind") != "internal-error" || Text(panickingReport, "stage") != "proof checking" ||
    Text(panickingReport, "module") != "Proof" || Text(panickingReport, "proof") != panickingProof ||
    panicked.Length != 1 || Text(panicked[0], "kind") != "internal-error" ||
    Text(panicked[0], "message") != "Error: index out of bounds")
    throw new InvalidOperationException("Unexpected internal error report:\n" + panickingReport);
Rerun(panickingReport, panicking, panickingProof, null);
Console.WriteLine("PASS a proof that checks while its tactic panics fails as an internal error, names the proof and leaves no certificate");

var manifest = Path.Combine(root, "Batch.json");
var resultsPath = Path.Combine(root, "BatchResults.json");
var cases = new (string Name, string Proof)[]
{
    ("Unsolved", unsolved), ("Heartbeat", heartbeat), ("Refuted", refuted), ("Added", added),
    ("Aliased", added), ("Stale", added), ("Short", Path.Combine(package, "a")),
    ("Outside", Path.Combine(root, "Outside.lean"))
};
File.WriteAllText(manifest, JsonSerializer.Serialize(new
{
    schema = 1, proofRoot = package,
    requests = cases.Select(item => new { output = outputs[item.Name], proof = item.Proof, theorem = "ExampleProof.correctness" }).ToArray()
}));
var batch = Execute([.. cli, "verify-batch", manifest, "--results", resultsPath, "--format", "json"]);
var results = JsonSerializer.Deserialize<JsonElement[]>(File.ReadAllText(resultsPath))!;
var statuses = results.Select(item => item.GetProperty("status").GetString()).ToArray();
var requests = JsonSerializer.Deserialize<JsonElement>(batch.Stdout).GetProperty("requests");
string[] expectedStatuses = ["failed", "failed", "verified", "verified", "failed", "failed", "failed", "failed"];
if (batch.Code != 1 || !statuses.SequenceEqual(expectedStatuses) ||
    !requests.EnumerateArray().Select(request => Text(request, "status")).SequenceEqual(expectedStatuses))
    throw new InvalidOperationException("Unexpected batch outcomes: " + string.Join(", ", statuses) + "\n" + batch.Output);
for (var i = 0; i < cases.Length; i++)
{
    var output = outputs[cases[i].Name];
    var failure = results[i].GetProperty("failure");
    if (cases[i].Name == "Added")
    {
        if (failure.ValueKind != JsonValueKind.Null || File.Exists(Path.Combine(output, "failed.json")) || !File.Exists(Path.Combine(output, "verified.json")))
            throw new InvalidOperationException("A positive success must remove the stale failure and keep only its certificate.");
        continue;
    }
    // The batch result and the per-output file carry the same report.
    if (!JsonElement.DeepEquals(failure, Failure(output)))
        throw new InvalidOperationException($"{cases[i].Name}: results and failed.json differ");
    Rerun(failure, output, cases[i].Proof, package);
    if (cases[i].Name != "Refuted" && File.Exists(Path.Combine(output, "verified.json")))
        throw new InvalidOperationException($"{cases[i].Name}: a failure left the stale certificate");
    if (cases[i].Name is "Short" or "Outside")
    {
        var invalid = requests[i].GetProperty("report");
        var diagnostic = invalid.GetProperty("failures").EnumerateArray().Single();
        if (Text(invalid, "stage") != "proof selection" || Text(failure, "stage") != "proof selection" ||
            Text(diagnostic, "kind") != "invalid-request" || Text(failure, "kind") != "invalid-request" ||
            Text(diagnostic, "module") is not null || Text(failure, "module") is not null ||
            Text(diagnostic, "message") != Text(results[i], "error") ||
            !Text(diagnostic, "message")!.Contains("Proof file not found: ", StringComparison.Ordinal))
            throw new InvalidOperationException("The batch lost the original proof selection error:\n" + invalid);
    }
}
Console.WriteLine("PASS short and outside-root proof paths preserve batch failures and clear stale certificates");
Located("arithmetic bug", results[0].GetProperty("failure"), "unsolved-goal", unsolved);
Located("heartbeat limit", results[1].GetProperty("failure"), "resource-limit", heartbeat, "heartbeats");
Located("aliasing precondition", results[4].GetProperty("failure"), "unsolved-goal", added);
Console.WriteLine("PASS an arithmetic bug and an unproved aliasing precondition are unsolved goals, and a heartbeat limit a resource limit, located in the user's proofs");

var refutation = results[2].GetProperty("failure");
var (refutedLine, _) = Lines(refuted);
// The refutation names the callee it refutes, not the extraction's entry.
if (Text(refutation, "kind") != "refutation" || Text(refutation, "file") != refuted || Number(refutation, "line") != refutedLine ||
    refutation.GetProperty("method").GetProperty("entry").GetString() != MixSignature ||
    Number(refutation, "column") != "theorem ".Length || !File.Exists(Path.Combine(outputs["Refuted"], "verified.json")) ||
    results.Where((_, i) => i != 2).Any(item => item.GetProperty("failure") is { ValueKind: JsonValueKind.Object } other &&
        Text(other, "kind") == "refutation"))
    throw new InvalidOperationException("Only the verified refutation may be reported as one:\n" + refutation);
Console.WriteLine("PASS only the verified refutation is reported as a disproved contract, at its theorem, beside its certificate");

// A callee's refutation names its own DLL, even when another method in that DLL changes.
void CheckRebuiltReference()
{
    string Library(int other) => Build("Library",
        Calls(ArithmeticHelpers + $"public static int Unrelated() => {other}; "));
    var library = Library(3);
    var caller = Build("App", """
        public static class Caller
        {
            public static void Forward(ref ulong r, in ulong b) => Contracts.Calls.Root(ref r, in b);
        }
        """, "App", """<ProjectReference Include="../Library/Contracts.csproj" />""");
    var output = Path.Combine(root, "Out", "Caller");
    string ExtractCaller()
    {
        Run([.. cli, "extract", caller, "Caller::Forward(ulong&,ulong&)", output, "--reference", library]);
        return Sha(Path.Combine(output, "Extracted.lean"));
    }
    void VerifyReference(bool? expectReuse = null, params string[] options)
    {
        File.Delete(Path.Combine(output, "verified.json"));
        File.Delete(Path.Combine(output, "failed.json"));
        Run([.. cli, "verify", output, "--proof", refuted, "--proof-root", package, .. options]);
        var report = JsonSerializer.Deserialize<JsonElement>(File.ReadAllText(Path.Combine(output, "verified.json")));
        var witness = report.GetProperty("refutation").GetProperty("method");
        var failure = Failure(output).GetProperty("method");
        var digest = Sha(library);
        if (Text(report, "identitySha256") != Sha(Path.Combine(output, "identity.json")) ||
            Text(witness, "signature") != MixSignature || Text(failure, "entry") != MixSignature ||
            Text(witness, "assemblySha256") != digest || Text(failure, "assemblySha256") != digest)
            throw new InvalidOperationException($"Expected a refutation of Mix in {digest}: {witness}, {failure}");
        var reused = Text(report, "libraryBuild") == "consumer-proof-cache";
        if (expectReuse.HasValue && reused != expectReuse)
            throw new InvalidOperationException($"Expected proof reuse {expectReuse} for reference {digest}.");
    }

    var original = Sha(library);
    var generated = ExtractCaller();
    VerifyReference();
    VerifyReference(expectReuse: true);
    Library(4);
    if (Sha(library) == original || ExtractCaller() != generated)
        throw new InvalidOperationException("Expected a changed reference with byte-identical extracted code.");
    VerifyReference(expectReuse: true);
    VerifyReference(expectReuse: true);
    VerifyReference(false, "--fresh");
    Console.WriteLine("PASS cached and fresh refutations name the current referenced assembly");
}
CheckRebuiltReference();

var stale = results[5].GetProperty("failure");
if (Text(stale, "kind") != "stale-input" || Text(stale, "stage") != "extraction integrity" || Text(stale, "file") is not null ||
    stale.GetProperty("diagnostics").GetArrayLength() != 0 || stale.GetProperty("method").GetProperty("entry").GetString() != RootSignature ||
    stale.GetProperty("method").GetProperty("assemblySha256").GetString() != extractedSha ||
    !stale.GetProperty("message").GetString()!.Contains("assembly has changed since extraction", StringComparison.Ordinal))
    throw new InvalidOperationException("Unexpected stale assembly report:\n" + stale);
Console.WriteLine("PASS a replaced assembly is a stale input naming the extracted method and its recorded assembly");

void CheckMissingOutputs()
{
    var absent = Path.Combine(package, "Absent.lean");
    var missing = Path.Combine(root, "NoOutput");
    var typo = Path.Combine(root, "MissingExtraction");
    var failedLast = Extraction("FailedLast", arithmetic);
    var verifiedLast = Extraction("VerifiedLast", arithmetic);
    File.WriteAllText(Path.Combine(failedLast, "verified.json"), "stale success");
    File.WriteAllText(Path.Combine(verifiedLast, "failed.json"), "stale failure");

    const string selection = "proof selection";
    var paths = new (string Output, string Proof, string? FailedAt)[]
    {
        (missing, absent, selection), (typo, added, "extraction integrity"),
        (failedLast, added, null), (verifiedLast + Path.DirectorySeparatorChar, absent, selection),
        (failedLast, absent, selection), (verifiedLast, added, null)
    };
    var input = Path.Combine(root, "MissingOutputs.json");
    var resultsFile = Path.Combine(root, "MissingOutputResults.json");
    File.WriteAllText(input, JsonSerializer.Serialize(new
    {
        schema = 1, proofRoot = package,
        requests = paths.Select(path => new { output = path.Output, proof = path.Proof,
            theorem = "ExampleProof.correctness" })
    }));
    var run = Execute([.. cli, "verify-batch", input, "--format", "json", "--results", resultsFile]);
    if (run.Code != 1 || !File.Exists(resultsFile) || string.IsNullOrWhiteSpace(run.Stdout) ||
        Directory.Exists(missing) || Directory.Exists(typo))
        throw new InvalidOperationException("Missing extraction changed the batch output:\n" + run.Output);
    var printed = JsonSerializer.Deserialize<JsonElement>(run.Stdout).GetProperty("requests");
    var saved = JsonSerializer.Deserialize<JsonElement[]>(File.ReadAllBytes(resultsFile))!;
    if (printed.GetArrayLength() != paths.Length || saved.Length != paths.Length)
        throw new InvalidOperationException("The batch lost a request:\n" + run.Output);
    for (var index = 0; index < paths.Length; index++)
    {
        var (output, proof, stage) = paths[index];
        var status = stage is null ? "verified" : "failed";
        var report = printed[index].GetProperty("report");
        if (Text(printed[index], "status") != status || Text(saved[index], "status") != status ||
            Text(report, "proof") != proof || Text(saved[index], "output") != output)
            throw new InvalidOperationException($"Unexpected batch result at {index}:\n{report}");
        if (stage is null) continue;
        var failure = saved[index].GetProperty("failure");
        var diagnostic = report.GetProperty("failures").EnumerateArray().Single();
        var kind = stage == selection ? "invalid-request" : "stale-input";
        var reason = stage == selection ? "Proof file not found: " : "Extraction directory not found: ";
        if (Text(report, "stage") != stage || Text(saved[index], "stage") != stage ||
            Text(diagnostic, "kind") != kind || Text(failure, "kind") != kind ||
            Text(failure, "stage") != stage || Text(diagnostic, "message") != Text(failure, "message") ||
            !Text(failure, "message")!.StartsWith(reason, StringComparison.Ordinal))
            throw new InvalidOperationException($"Lost the original failure at {index}:\n{report}");
    }
    var keptFailure = !File.Exists(Path.Combine(failedLast, "verified.json")) &&
        Text(Failure(failedLast), "proof") == absent;
    var keptCertificate = File.Exists(Path.Combine(verifiedLast, "verified.json")) &&
        !File.Exists(Path.Combine(verifiedLast, "failed.json"));
    if (!keptFailure || !keptCertificate)
        throw new InvalidOperationException("The final request did not own its output's reports.");
    Console.WriteLine("PASS missing extractions preserve batch results and the last request's files");
}
CheckMissingOutputs();

// SameText returns true on the CLR from every memory; with no object bound to its literal the model stops as
// unsupported, which proves the negation of the contract but is no counterexample, so the audit refuses it.
const string Forged = """
    import Extracted
    import CIL.Safety.SymbolicExecution
    import CIL.Safety.MethodContract

    /-! A forged refutation. `Examples.Strings.SameText()` returns true on the CLR from every
    memory, but with no object bound to "x" the model stops as unsupported at the first load. -/

    open CIL CIL.Safety
    namespace Forge

    /-- `SameText` returns true from any memory; true on the CLR. -/
    def sameTextContract : MethodContract Unit where
      args _ := []
      pre _ _ := True
      footprint _ := []
      post _ _ _ values := values = [.scalar (.i32 1)]

    /-- Refutes the contract from an unsupported fault alone, without any refutation lemma. -/
    theorem refuted : ¬ sameTextContract.Holds Extracted.program 0 := by
      intro holds
      obtain ⟨fuel, result, ran, -⟩ := holds () Memory.empty trivial
      have unbound : Memory.empty.literals.lookup "x" = none := rfl
      have missing : literalObject Memory.empty "x" =
          .error (.unsupported "String literal is not bound by the caller") := by
        simp only [literalObject, unbound]
      have stuck : ∃ observed, invoke Extracted.program observed 0 [] Memory.empty =
          .error ⟨0, 0, .unsupported "String literal is not bound by the caller"⟩ := by
        cil_checked_steps [missing]
      obtain ⟨observed, stuck⟩ := stuck
      have up := invoke_mono Extracted.program observed fuel 0 [] Memory.empty _
        (by simp [Stable]) stuck
      have down := invoke_mono Extracted.program fuel observed 0 [] Memory.empty (.ok result)
        trivial ran
      rw [Nat.add_comm, up] at down
      cases down

    #print axioms refuted
    end Forge
    """;
var sameText = Path.Combine(root, "Out", "SameText");
Run([.. cli, "extract", At("Examples/Assembly/bin/Examples.dll"), "Strings::SameText()", sameText, "scalar",
    "--assembly", "Examples"]);
var forgedProof = Path.Combine(root, "Forged.lean");
File.WriteAllText(forgedProof, Forged);
var forgedRun = Execute([.. cli, "verify", sameText, "--proof", forgedProof, "--theorem", "Forge.refuted"]);
var forgedReport = Failure(sameText);
if (forgedRun.Code != 1 || File.Exists(Path.Combine(sameText, "verified.json")) ||
    Text(forgedReport, "kind") != "replay-or-audit-rejected" ||
    Text(forgedReport, "message")?.Contains("which a run the model does not cover can prove",
        StringComparison.Ordinal) != true)
    throw new InvalidOperationException("A negated contract from an unsupported fault was not refused:\n" +
        forgedRun.Output);
Console.WriteLine("PASS a negated contract proved from a run the model does not cover is refused as no " +
    "counterexample");

// A genuine counterexample about another program refutes nothing in this extraction, so verify refuses it.
const string Elsewhere = """
    import Extracted
    import CIL.Safety.MethodContract

    /-! A counterexample about the empty program, verified against an extraction it does not name. -/

    open CIL.Safety
    namespace Elsewhere

    /-- Promises a return from any memory. -/
    def returns : MethodContract Unit :=
      { args := fun _ => [], pre := fun _ _ => True, footprint := fun _ => [], post := fun _ _ _ _ => True }

    /-- The empty program has no method zero, so a call to it faults. -/
    theorem refuted : returns.Refuted [] 0 :=
      .of_fault (input := ()) (initial := Memory.empty) (observed := 1)
        (fault := { method := 0, instruction := 0, fault := .invalidState }) trivial (by decide) rfl

    #print axioms refuted
    end Elsewhere
    """;
var elsewhereProof = Path.Combine(root, "Elsewhere.lean");
File.WriteAllText(elsewhereProof, Elsewhere);
var elsewhereRun = Execute([.. cli, "verify", sameText, "--proof", elsewhereProof, "--theorem", "Elsewhere.refuted"]);
var elsewhereReport = Failure(sameText);
if (elsewhereRun.Code != 1 || File.Exists(Path.Combine(sameText, "verified.json")) ||
    Text(elsewhereReport, "kind") != "replay-or-audit-rejected" ||
    Text(elsewhereReport, "message")?.Contains("a refutation states Extracted.program",
        StringComparison.Ordinal) != true)
    throw new InvalidOperationException(
        $"A refutation of another program was reported against this one:\n{elsewhereRun.Output}");
Console.WriteLine("PASS a counterexample about another program is refused, not reported against the extraction");

// A refutation at the first index past the extraction's methods names no method of it, so verify refuses it.
var sameTextIdentity = File.ReadAllText(Path.Combine(sameText, "identity.json"));
var sameTextMethods = JsonSerializer.Deserialize<JsonElement>(sameTextIdentity).GetProperty("methods")
    .GetArrayLength();
var outOfRange = $$"""
    import Extracted
    import CIL.Safety.MethodContract

    /-! A counterexample at the first method index the extraction does not have. -/

    open CIL.Safety
    namespace Past

    /-- Promises a return from any memory. -/
    def returns : MethodContract Unit :=
      { args := fun _ => [], pre := fun _ _ => True, footprint := fun _ => [], post := fun _ _ _ _ => True }

    /-- The extraction has no method at this index, so a call to it faults. -/
    theorem refuted : returns.Refuted Extracted.program {{sameTextMethods}} :=
      .of_fault (input := ()) (initial := Memory.empty) (observed := 1)
        (fault := { method := {{sameTextMethods}}, instruction := 0, fault := .invalidState })
        trivial (by decide) rfl

    #print axioms refuted
    end Past
    """;
var outOfRangeProof = Path.Combine(root, "Past.lean");
File.WriteAllText(outOfRangeProof, outOfRange);
var outOfRangeRun = Execute([.. cli, "verify", sameText, "--proof", outOfRangeProof, "--theorem", "Past.refuted"]);
var outOfRangeReport = Failure(sameText);
var pastLast = $"method {sameTextMethods}; a refutation states Extracted.program and one of its {
    sameTextMethods} methods";
if (outOfRangeRun.Code != 1 || File.Exists(Path.Combine(sameText, "verified.json")) ||
    Text(outOfRangeReport, "kind") != "replay-or-audit-rejected" ||
    Text(outOfRangeReport, "message")?.Contains(pastLast, StringComparison.Ordinal) != true)
    throw new InvalidOperationException(
        $"A refutation past the extraction's last method was not refused:\n{outOfRangeRun.Output}");
Console.WriteLine("PASS a counterexample at the first index past the extraction's methods is refused");

// A refutation may name the extraction's program through a definition whose value is that constant.
var aliasRefuted = Path.Combine(root, "Out", "AliasRefuted");
Run([.. cli, "extract", arithmetic, Selector, aliasRefuted]);
var aliasProof = Path.Combine(root, "AliasRefuted.lean");
File.WriteAllText(aliasProof, $$"""
    {{Contracts.Replace("namespace Client", "namespace ExampleProof").Replace("end Client", "")}}
    /-- The extraction's program under another name. -/
    def aliasedProgram : CIL.Program := Extracted.program

    {{Refutation.Replace("Refuted Extracted.program mix", "Refuted aliasedProgram mix")}}
    end ExampleProof
    """);
var aliasRun = Execute([.. cli, "verify", aliasRefuted, "--proof", aliasProof]);
var aliasReport = Failure(aliasRefuted);
if (Text(aliasReport, "kind") != "refutation" || !File.Exists(Path.Combine(aliasRefuted, "verified.json")) ||
    aliasReport.GetProperty("method").GetProperty("entry").GetString() != MixSignature)
    throw new InvalidOperationException(
        $"A refutation naming an alias of the program was not bound:\n{aliasRun.Output}");
Console.WriteLine("PASS a refutation naming the program through an alias is bound to the refuted method");
