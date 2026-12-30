#!/usr/bin/env dotnet
#:property PublishAot=false
#:property EnforceCodeStyleInBuild=true
#:property GenerateDocumentationFile=true
#:property WarningsAsErrors=IDE0005
#:include Verification/Verification.cs
#:include Checking/DeepChecks.cs
#:include Checking/FailureReports.cs
#:include Checking/LeanDiagnostics.cs
#:include Checking/BindingImage.cs
#:include Checking/DeepCheckInputs.cs
#:include Checking/BatchVerification.cs
#:include Checking/CoreExamples.cs
#:include Checking/CertificateCases.cs
#:include CI/ExportVerificationSuites.cs
#:include CI/VerificationSuites.cs

using System.Text.Json;

// A relocated shared runner must not execute an older suite plan after its source changes.
var fixtureManifest = Environment.GetEnvironmentVariable(FixtureManifestEnvironment);
if (!string.IsNullOrEmpty(fixtureManifest) && RunsFromFixtures(fixtureManifest) &&
    PreparedFixtureCommand("scripts/Test.cs", []) is null)
{
    Run(["dotnet", "run", "--file", At("scripts/Test.cs"), "--", .. args], streamOutput: true,
        environment: new Dictionary<string, string> { [FixtureManifestEnvironment] = "" });
    return;
}

string suite = args switch
{
    [] => "all",
    ["--build-tools"] => "tools",
    ["--suite", string name] when name == "all" || VerificationSuites.Names().Contains(name) => name,
    _ => throw new ArgumentException(
        $"Usage: dotnet run --file scripts/Test.cs -- [--suite all|{string.Join('|', VerificationSuites.Names())}]")
};

using var verification = new Program();
var results = new List<string>();
var preparedFixtures = new HashSet<string>(StringComparer.Ordinal);

void RunFixture(string script, string[] arguments, bool streamOutput = false, string? progress = null)
{
    Run(FixtureCommand(script, arguments, preparedFixtures.Contains(script)),
        streamOutput: streamOutput, progress: progress);
}

var independentSuites = VerificationSuites.Independent.ToDictionary(entry => entry.Name,
    entry => (entry.Script, entry.Description, Arguments: entry.Arguments ?? []), StringComparer.Ordinal);
foreach (ExportSuite entry in ExportVerificationSuites.Plan())
    independentSuites.Add(entry.Name, (entry.Script, entry.Description, entry.Arguments));

void Passed(string name)
{
    results.Add(name);
    Console.WriteLine("PASS " + name);
}

void RunSuite(string name)
{
    (string script, string description, string[] arguments) = independentSuites[name];
    RunFixture(script, arguments, streamOutput: true, progress: "Suite " + name);
    Passed(description);
}

void SaveResults()
{
    File.WriteAllText(ResultsPath(), JsonSerializer.Serialize(new { suite, passed = results, count = results.Count }, Json) + "\n");
    Console.WriteLine($"All {results.Count} checks passed ({suite}).");
}

string ResultsPath() => At(suite == "all" ? "artifacts/test-results.json" : $"artifacts/test-results-{suite}.json");

// A failed run must never leave an earlier successful summary behind; a fresh checkout has no artifacts/ yet.
Directory.CreateDirectory(At("artifacts"));
if (suite != "tools") File.Delete(ResultsPath());

void Rejected(string[] command, string marker)
{
    var result = Execute(command);

    if (result.Code == 0 || !result.Output.Contains(marker))
        throw new InvalidOperationException($"Expected rejection ({marker}): {result.Code}\n{result.Output}");
}

var assembly = At("Examples/Assembly/bin/Examples.dll");
const string identity = "Examples";

var signatures = CoreExampleSignatures;

// Each suite can run in its own checkout, with only the projects it needs.
string[] tools = ["Extractor", "Examples/Assembly"];
var projects = new List<string>(tools);
// CI builds the shared tools once per run and ships their outputs to every suite job.
if (suite != "tools" && Environment.GetEnvironmentVariable(PrebuiltToolsEnvironment) == "true")
{
    if (!File.Exists(ExtractorPath) || !File.Exists(assembly))
        throw new InvalidOperationException(
            PrebuiltToolsEnvironment + " is set, but the extractor or example assembly is missing.");
    projects.RemoveAll(project => tools.Contains(project));
}
if (suite is "all" or VerificationSuites.Core)
    projects.AddRange(["Examples/Hardware/Hardware.cs", "Examples/Verify.cs", "Tests/MetadataMutator.cs",
        "Tests/MethodSelectors.cs", "scripts/Verify.cs"]);

var checks = new List<VerificationSuites.Check>();
if (suite is "all" or VerificationSuites.Replay) checks.AddRange(VerificationSuites.ReplayChecks);
if (suite is "all" or VerificationSuites.Packages) checks.AddRange(VerificationSuites.PackageChecks);
projects.AddRange(checks.Select(check => check.Script));
if (suite is "all" or "dispatch")
    projects.Add("Tests/NativeProbe");
if (suite is "all" or "fsharp" or "generics") projects.Add("Examples/FSharp");
foreach (ExportSuite entry in ExportVerificationSuites.Plan())
    if (suite == "all" || suite == entry.Name)
        projects.AddRange(entry.Inputs.Where(path => path.EndsWith(".cs", StringComparison.Ordinal) &&
            File.ReadLines(At(path)).FirstOrDefault() == "#!/usr/bin/env dotnet"));

// Some independent suites prepare their entry script as part of dotnet run.
var inline = independentSuites.Where(entry => suite == "all" || entry.Key == suite)
    .Select(entry => entry.Value.Script).Except(projects, StringComparer.Ordinal);
foreach (var script in inline) RegisterInlineFixture(script);
var toBuild = projects.Distinct(StringComparer.Ordinal)
    .Where(project => !project.EndsWith(".cs", StringComparison.Ordinal) || SelectFixture(project, []) is null)
    .ToArray();
// Build project references (such as Extractor and Examples/Assembly) first, then precompile file-based scripts in parallel.
var msbuildProjects = toBuild.Where(project => !project.EndsWith(".cs", StringComparison.Ordinal)).ToArray();
var fileProjects = toBuild.Where(project => project.EndsWith(".cs", StringComparison.Ordinal)).ToArray();
void BuildProject(string project)
{
    var command = new List<string>
    {
        "dotnet", "build", project, "-c", "Release",
        "-p:EnforceCodeStyleInBuild=true", "-p:GenerateDocumentationFile=true"
    };

    if (project == "Examples/Hardware/Hardware.cs")
        command.AddRange(["--output", "Examples/Hardware/bin"]);

    var log = Run(command, streamOutput: true, progress: "Building " + project);

    if (log.Contains("IDE0005"))
        throw new InvalidOperationException("Unused imports: " + log);
}
foreach (string project in msbuildProjects) BuildProject(project);
if (fileProjects.Length > 0)
    ReservingMemory(1L << 30, () => Concurrently(fileProjects, BuildProject));
foreach (string project in fileProjects)
    if (project != "Examples/Hardware/Hardware.cs")
        preparedFixtures.Add(project);

if (suite == "tools") return;
Environment.SetEnvironmentVariable(ExtractorBuildEnvironment, ExtractorBuildIdentity());

foreach (var check in checks)
{
    RunFixture(check.Script, check.Arguments ?? [], streamOutput: true, progress: check.Progress);
    if (check.Result is { } result) Passed(result);
}
if (suite is not ("all" or VerificationSuites.Core))
{
    if (checks.Count == 0) RunSuite(suite);
    SaveResults();
    return;
}

RunFixture("Tests/MethodSelectors.cs", [], streamOutput: true, progress: "Method selector checks");
Passed("method selector aliases, overloads and actionable diagnostics");

// Keep the two large reference reductions out of the parallel build. Lake reuses their outputs.
var checkoutPackage = verification.CheckoutPackage();
foreach (var target in new[] { "Tests.RegionScaling", "Tests.CallIndexScaling", "Tests" })
{
    var output = Run(["lake", "build", target], checkoutPackage, streamOutput: true,
        progress: $"Building {target}");
    if (output.Contains("sorryAx", StringComparison.Ordinal))
        throw new InvalidOperationException($"{target} reported a dependency on sorryAx.");
}
Passed("every standalone Lean test module imported by Tests.lean");

verification.VerifyCoreExamples(At("artifacts"), Passed);

// Both selectors bind the same full identity; explicit mismatches must still fail.
const string fullIdentity = "Examples, Version=1.0.0.0, Culture=neutral, PublicKeyToken=null";
Run(Extract("check", assembly, fullIdentity, signatures["Add"], At("artifacts/Add")));

var manifest = JsonSerializer.Deserialize<JsonElement>(File.ReadAllText(At("artifacts/Add/identity.json")));

if (manifest.GetProperty("assemblyIdentity").GetString() != fullIdentity)
    throw new InvalidOperationException("Short selector did not retain the full assembly identity");

Passed("short and full assembly selectors retain exact identity");

foreach (var (field, wrongIdentity) in new[]
{
    ("version", fullIdentity.Replace("Version=1.0.0.0", "Version=2.0.0.0")),
    ("culture", fullIdentity.Replace("Culture=neutral", "Culture=en-US")),
    ("public key token", fullIdentity.Replace("PublicKeyToken=null", "PublicKeyToken=0000000000000000"))
})
{
    Rejected(Extract("check", assembly, wrongIdentity, signatures["Add"], At("artifacts/Add")), "assembly identity");
    Passed("explicit assembly identity mismatch rejected: " + field);
}

// Exercise feature selection with a separate assembly.
verification.Verify(At("Examples/Hardware/bin/Examples.Hardware.dll"),
    "Examples.Hardware", "System.Boolean Examples.Hardware::Available()",
    At("Examples/Proofs/Hardware.lean"), At("artifacts/Hardware"));
Passed("independent hardware assembly");

// The addition contract Add.lean proves as `holds` is refuted for the subtraction implementation by a
// kernel-checked counterexample, which must state that statement's counterexample predicate.
var add = verification.Verify(assembly, identity, signatures["Add"], At("Examples/Proofs/Add.lean"),
    At("artifacts/AddContract"), theorem: "ExampleProof.holds", statement: new(Term: true));
var expectedAddition = add.statementIdentity!.term!.Value.GetRawText();
var wrongAdd = verification.Verify(assembly, identity, signatures["WrongAdd"], At("Examples/Proofs/WrongAdd.lean"),
    At("artifacts/WrongAdd"), theorem: CoreExampleTheorems["WrongAdd"], existingArtifacts: true,
    statement: new(Term: false, Expected: expectedAddition, Refuted: true));
if (wrongAdd.refutation?.method.signature != signatures["WrongAdd"])
    throw new InvalidOperationException("Subtraction has no verified refutation of the addition contract");

Passed("incorrect addition refuted against the addition contract Add.lean proves");

// Unsupported instructions and malformed metadata must fail during extraction.
Rejected(Extract("extract", assembly, identity, "System.Int32 Examples.Arithmetic::Unsupported(System.Int32)", At("artifacts/Unsupported")), "Unsupported instruction");
Passed("unsupported array allocation rejected");

Directory.CreateDirectory(At("artifacts/mutations"));

var markers = new Dictionary<string, string>
{
    ["synchronized"] = "Unsupported method metadata",
    ["framework"] = "target framework",
    ["identity"] = "assembly identity",
    ["field"] = "Invalid field layout",
    ["local"] = "Unsupported type",
    ["initializer"] = "static initialisation",
    ["runtime-scope"] = "Unsupported type identity"
};

foreach (var (mutation, marker) in markers)
{
    var dll = At($"artifacts/mutations/{mutation}.dll");

    RunFixture("Tests/MetadataMutator.cs", [assembly, dll, mutation]);
    Rejected(Extract("extract", dll, identity, signatures[mutation == "field" ? "Struct" : "Add"], At($"artifacts/mutations/{mutation}")), marker);
    Passed("metadata rejection: " + mutation);
}

// A short selector must not allow a rebuilt assembly to reuse an old report.
var changedVersionDll = At("artifacts/mutations/version.dll");

RunFixture("Tests/MetadataMutator.cs", [assembly, changedVersionDll, "version"]);
Rejected(Extract("check", changedVersionDll, identity, signatures["Add"], At("artifacts/Add")), "Stale or mismatched");
Passed("changed assembly version rejected with short selector");

// Verify static data from an assembly with a generated RVA field.
var staticDll = At("artifacts/mutations/static.dll");

RunFixture("Tests/MetadataMutator.cs", [assembly, staticDll, "static-data"]);
verification.Verify(staticDll, identity, signatures["Add"], At("Examples/Proofs/StaticData.lean"), At("artifacts/StaticData"));
Passed("identity-bound static RVA data");

// Changing generated code, the assembly, the proof or the profile invalidates artifacts.
var addOutput = At("artifacts/Add");
var generated = Path.Combine(addOutput, "Extracted.lean");
var saved = File.ReadAllBytes(generated);

try
{
    File.AppendAllText(generated, "\n-- stale\n");
    Rejected(Extract("check", assembly, identity, signatures["Add"], addOutput), "Stale or mismatched");
}
finally
{
    File.WriteAllBytes(generated, saved);
}

Passed("tampered generated CIL rejected");

Rejected(Extract("check", staticDll, identity, signatures["Add"], addOutput), "Stale or mismatched");
Passed("different compiled assembly rejected");

var failed = false;

try
{
    verification.Verify(assembly, identity, signatures["Add"], At("Examples/Proofs/Choose.lean"), addOutput, check: true);
}
catch (InvalidOperationException error) when (error.Message.Contains("Stale verification report"))
{
    failed = true;
}

if (!failed)
    throw new InvalidOperationException("Changed proof accepted");

Passed("changed proof identity rejected");

var reportPath = Path.Combine(addOutput, "verified.json");
var savedReport = File.ReadAllText(reportPath);
try
{
    foreach (var (name, text) in CertificateCases.Refused(savedReport))
    {
        File.WriteAllText(reportPath, text);
        failed = false;
        try
        {
            verification.Verify(assembly, identity, signatures["Add"], At("Examples/Proofs/Add.lean"), addOutput,
                check: true);
        }
        // Only the certificate rule words its refusal this way; a later input check would not.
        catch (InvalidOperationException error) when (error.Message.StartsWith("Stale verification report: ",
            StringComparison.Ordinal))
        {
            failed = true;
        }
        if (!failed)
            throw new InvalidOperationException("Certificate with " + name + " accepted");
    }
}
finally
{
    File.WriteAllText(reportPath, savedReport);
}
verification.Verify(assembly, identity, signatures["Add"], At("Examples/Proofs/Add.lean"), addOutput, check: true);
// A default certificate serves only a default run, and a well-formed deep one only a deep run.
if (CertificateProblem(savedReport, BindingMode.Default) is { } defaultProblem)
    throw new InvalidOperationException("Default certificate refused: " + defaultProblem);
if (CertificateProblem(savedReport, BindingMode.Deep) is null)
    throw new InvalidOperationException("Default certificate accepted where a deep one is required");
if (CertificateProblem(CertificateCases.Deep(savedReport), BindingMode.Deep) is { } deepProblem)
    throw new InvalidOperationException("Deep certificate refused where a deep one is required: " + deepProblem);
Passed("certificates of another schema, mode or binding fact list rejected");

Rejected(Extract("check", assembly, identity, signatures["Add"], addOutput, "x64-v3"), "Stale or mismatched");
Passed("different feature profile rejected");

// The default command still runs every suite locally.
if (suite == "all")
    foreach (var name in independentSuites.Keys)
        RunSuite(name);

// Write the summary only after every check succeeds.
SaveResults();
