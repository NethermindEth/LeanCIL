#!/usr/bin/env dotnet
#:property PublishAot=false
#:include ../scripts/Verification/Verification.cs
#:include ../scripts/Checking/DeepChecks.cs
#:include ../scripts/Checking/FailureReports.cs
#:include ../scripts/Checking/LeanDiagnostics.cs
#:include ../scripts/Checking/BindingImage.cs
#:include ../scripts/Checking/DeepCheckInputs.cs

using System.Collections.Concurrent;
using System.Diagnostics;
using System.Text.Json;
using System.Text.RegularExpressions;

string[] cli = ["dotnet", ExtractorPath];
// Leave room for Lean's temporary module outputs below a watched proof on Windows.
var root = At("artifacts/ProofWorkspace-" + Guid.NewGuid().ToString("N")[..8]);
var consumer = Path.Combine(root, "Consumer");
var package = Path.Combine(root, "Package");
Directory.CreateDirectory(Path.Combine(package, "Client"));
// A four-limb struct with a static constructor and symbols stands in for any consumer library type.
const string method = "Workspace.Wide::get_IsZeroOrOne()";
const string initializedType = "Workspace.Wide";
const string shiftedBody = "((u0 >> 1) | u1 | u2 | u3) == 0";
const string unshiftedBody = "(u0 | u1 | u2 | u3) == 0";
// A second method in its own file, so editing it moves no sequence point of the first.
const string twiceMethod = "Workspace.Arith::Twice(ulong)";
const string twiceBody = "x + x;";
const string changedTwiceBody = "x + x + 1;";
Directory.CreateDirectory(consumer);
var project = Path.Combine(consumer, "Workspace.csproj");
var analyzer = At("SourceDiagnostics/bin/Nethermind.LeanCIL.SourceDiagnostics.dll");
File.WriteAllText(project, $"""
    <Project Sdk="Microsoft.NET.Sdk">
      <PropertyGroup><TargetFramework>net11.0</TargetFramework><Optimize>true</Optimize></PropertyGroup>
      <PropertyGroup>
        <WarningsAsErrors>$(WarningsAsErrors);LCIL0001;CS8034;AD0001</WarningsAsErrors>
      </PropertyGroup>
      <ItemGroup Condition="Exists('LeanCIL.methods.txt')">
        <AdditionalFiles Include="LeanCIL.methods.txt" />
        <Analyzer Include="{Path.GetRelativePath(consumer, analyzer)}" />
      </ItemGroup>
      <Target Name="RecordWatchBuild" BeforeTargets="PrepareForBuild">
        <WriteLinesToFile File="$(MSBuildProjectDirectory)/watch-builds.txt" Lines="build" Overwrite="false" />
      </Target>
      <Target Name="SaveWatchSource" AfterTargets="Build" Condition="Exists('watch-save.txt')">
        <Move SourceFiles="watch-save.txt" DestinationFiles="Arith.cs" />
      </Target>
    </Project>
    """);
var wide = Path.Combine(consumer, "Wide.cs");
File.WriteAllText(wide, """
    namespace Workspace;

    public readonly struct Wide(ulong u0, ulong u1, ulong u2, ulong u3)
    {
        public static readonly Wide Zero = default;
        public static readonly Wide One = new(1, 0, 0, 0);

        readonly ulong u0 = u0, u1 = u1, u2 = u2, u3 = u3;

        public bool IsZeroOrOne => ((u0 >> 1) | u1 | u2 | u3) == 0;
    }
    """);
var arith = Path.Combine(consumer, "Arith.cs");
File.WriteAllText(arith, """
    namespace Workspace;

    public static class Arith
    {
        public static ulong Twice(ulong x) => x + x;
        public static object Box(ulong x) => x;
    }
    """);
// Compiled between the other two: editing the first body moves the later ones, whose evidence must not change.
var third = Path.Combine(consumer, "Third.cs");
File.WriteAllText(third, """
    namespace Workspace;

    public static class Third
    {
        public static ulong Thrice(ulong x) => x + x + x;
    }

    public sealed class Settings
    {
        public ulong Limit { get; init; }
    }
    """);
Console.WriteLine("Building the workspace consumer fixture");
Run(["dotnet", "build", project, "-c", "Release"]);
var assembly = Path.Combine(consumer, "bin", "Workspace.dll");
var revision = Run(["git", "rev-parse", "HEAD"], Root).Trim();
File.WriteAllText(Path.Combine(package, "lakefile.toml"),
    "name = \"consumer\"\n[[require]]\nname = \"leancil\"\ngit = " + JsonSerializer.Serialize(Root.Replace('\\', '/')) +
    "\nrev = \"" + revision + "\"\n[[lean_lib]]\nname = \"Client\"\n");
File.Copy(At("lean-toolchain"), Path.Combine(package, "lean-toolchain"));
var proof = Path.Combine(package, "Proof.lean");
// A proof written before its method was selected names no method; the editor does not resolve that import.
File.WriteAllText(proof, "import Extracted\n#check Extracted.program\n");
Run(["lake", "update"], package);
var framework = Path.Combine(package, ".lake", "packages", "leancil");
// The editor library is the package's own; Lake resolves the pinned framework to the cached certified library.
var editor = Path.Combine(package, ".lake", "leancil");
var editorBuild = Path.Combine(package, ".lake", "leancil-editor", ".lake", "build");
var compiledModules = Path.Combine(editorBuild, "lib", "lean");
string[] command = [.. cli, "workspace", assembly, method, "--profile", "scalar", "--proof", proof,
    "--theorem", "WorkspaceProof.selectedMethod", "--assume-initialized", initializedType];

// The module a proof imports for its method, as the workspace command prints it.
string KeyOf(string output) => WorkspaceImport.Match(output) is { Success: true } match
    ? match.Groups[1].Value : throw new InvalidOperationException("The workspace named no module: " + output);
// Lake builds imports exactly as the language server's setup-file does for a file outside any library.
(int Code, string Output) CheckProof(string file)
{
    var result = Execute(["lake", "lean", file], package);
    return (result.Code, result.Output);
}
string CheckedProof()
{
    var result = CheckProof(proof);
    if (result.Code != 0) throw new InvalidOperationException("The proof does not check in place: " + result.Output);
    return result.Output;
}
int CodeLength(string key)
{
    var probe = Path.Combine(package, "CodeLength.lean");
    File.WriteAllText(probe, $"import Extracted.{key}\n#eval Extracted.method0.code.length\n");
    try
    {
        var printed = Run(["lake", "lean", probe], package);
        return int.Parse(InstructionCount.Match(printed).Groups[1].Value);
    }
    finally { File.Delete(probe); }
}
void Edit(string file, string from, string to)
{
    var text = File.ReadAllText(file);
    if (!text.Contains(from, StringComparison.Ordinal))
        throw new InvalidOperationException($"{file} does not contain {from}");
    File.WriteAllText(file, text.Replace(from, to, StringComparison.Ordinal));
}
void Rebuild(string from, string to)
{
    Edit(wide, from, to);
    Run(["dotnet", "build", project, "-c", "Release"]);
}
string[] EditorFiles() => [.. Directory.EnumerateFiles(editor, "*", SearchOption.AllDirectories)
    .Select(path => Path.GetRelativePath(editor, path).Replace('\\', '/')).Order(StringComparer.Ordinal)];

Console.WriteLine("Generating the editor extraction in the consumer package and checking the proof in place");
var created = Run(command);
var key = KeyOf(created);
var unkeyed = CheckProof(proof);
if (!created.Contains("Editor checking is not a certificate", StringComparison.Ordinal) ||
    !created.Contains("import ExtractedSymbols." + key, StringComparison.Ordinal) ||
    !created.Contains("replace it with import Extracted." + key, StringComparison.Ordinal) || unkeyed.Code == 0)
    throw new InvalidOperationException("A proof importing plain Extracted resolved or got no advice: " + created +
        "\n" + unkeyed.Output);
// A package that outlives the command keeps the cache entry it requires from removal by a pin beside the entry.
// A library supplied from outside the cache is never removed, so it gets no pin.
void RequirePinned(string owner)
{
    var frameworkPackage = Path.GetFullPath(Path.Combine(owner, ".lake", "leancil-framework"));
    var required = WorkspaceSource.Match(
        File.ReadAllText(Path.Combine(frameworkPackage, "lakefile.toml"))).Groups[1].Value;
    var pins = Directory.EnumerateFiles(Path.GetDirectoryName(required)!, Path.GetFileName(required) + ".pin-*")
        .Select(File.ReadAllText).ToArray();
    var cached = Sha256Pattern.IsMatch(Path.GetFileName(required)) &&
        SamePath(Path.GetDirectoryName(required)!, LibraryCacheRoot);
    if (cached && !pins.Contains(frameworkPackage))
        throw new InvalidOperationException("No pin beside " + required + " names the package " + frameworkPackage);
    if (!cached && pins.Length != 0)
        throw new InvalidOperationException("A library outside the cache was pinned: " + required);
}
RequirePinned(package);
var helper = Path.Combine(package, "Client", "Support.lean");
File.WriteAllText(helper, $"""
import Extracted.{key}
import ExtractedSymbols.{key}
namespace Client
theorem methodCount : Extracted.program.length = 1 := rfl
theorem methodIdentity : Extracted.method0Signature =
    "System.Boolean Workspace.Wide::get_IsZeroOrOne()" := rfl
#print axioms methodCount
#print axioms methodIdentity
end Client
""");
File.WriteAllText(proof, """
import Client.Support
namespace WorkspaceProof
theorem selectedMethod : Extracted.program.length = 1 ∧ Extracted.method0Signature =
    "System.Boolean Workspace.Wide::get_IsZeroOrOne()" :=
  ⟨Client.methodCount, Client.methodIdentity⟩
#print axioms selectedMethod
end WorkspaceProof
""");
// Only the editor library's keyed modules and the selection record are written; none is a report or receipt.
string[] editorFiles = [$"Extracted/{key}.lean", $"ExtractedSymbols/{key}.lean", $"selections/{key}/selection.json"];
if (!EditorFiles().SequenceEqual(editorFiles) ||
    Directory.EnumerateFiles(package, "*", SearchOption.AllDirectories)
        .Any(path => Path.GetFileName(path) is "verified.json" or "verification.json" or "receipt.json"))
    throw new InvalidOperationException("An editor workspace must never publish a certificate: " +
        string.Join(", ", EditorFiles()));
if (Run(["git", "status", "--porcelain"], framework).Length != 0)
    throw new InvalidOperationException("The editor extraction changed the framework checkout's tracked files.");
// A framework build in the package, copied or compiled, would be a second one beside the certified library.
if (Directory.Exists(Path.Combine(framework, ".lake")) ||
    Directory.EnumerateFiles(Path.Combine(package, ".lake"), "*.olean", SearchOption.AllDirectories)
        .Any(path => Path.GetRelativePath(package, path).Split('/', '\\').Any(part => part is "CIL" or "CIL.olean")))
    throw new InvalidOperationException("The pinned package holds a framework build of its own.");
var codeLength = CodeLength(key);
File.AppendAllText(proof, $"""

example : Extracted.method0.code.length = {codeLength} := by
  trace_state
  decide
""");
var goals = CheckedProof();
if (!goals.Contains($"⊢ Extracted.method0.code.length = {codeLength}", StringComparison.Ordinal))
    throw new InvalidOperationException("Editing the proof in place did not show its goal: " + goals);
Console.WriteLine("PASS the proof checks in place against its keyed extraction and shows its goals; plain Extracted " +
    "is not generated and the command names the import to use");

// A helper the package gains after the first run states a fact about the method body, not just its identity.
var body = Path.Combine(package, "Client", "Body.lean");
void WriteBody(int length) => File.WriteAllText(body, $"""
import Extracted.{key}
namespace Client
theorem codeLength : Extracted.method0.code.length = {length} := by decide
end Client
""");
WriteBody(codeLength);
Edit(proof, "import Client.Support\n", "import Client.Support\nimport Client.Body\n");
var compiled = Path.Combine(compiledModules, "Extracted", key + ".olean");
var compiledAt = File.GetLastWriteTimeUtc(compiled);
var editorAt = Directory.EnumerateFiles(editor, "*", SearchOption.AllDirectories)
    .ToDictionary(path => path, File.GetLastWriteTimeUtc);
Run(command);
// An unchanged method must leave the extraction and its build untouched, or every re-run rebuilds helpers.
if (File.GetLastWriteTimeUtc(compiled) != compiledAt ||
    editorAt.Any(entry => File.GetLastWriteTimeUtc(entry.Key) != entry.Value))
    throw new InvalidOperationException("Re-running for an unchanged method rewrote or rebuilt the extraction.");
CheckedProof();
Console.WriteLine("PASS a helper module added to the package is accepted; an unchanged re-run rebuilds nothing");

Console.WriteLine("Rebuilding the assembly with a different method body and refreshing in place");
var clock = Stopwatch.StartNew();
Rebuild(shiftedBody, unshiftedBody);
var rebuildTime = clock.Elapsed;
clock.Restart();
var refreshed = Execute(command);
var refreshTime = clock.Elapsed;
clock.Restart();
// Lake traces the helper through the keyed module, so its proof about the old body fails without any Lean edit.
var stale = CheckProof(proof);
var checkTime = clock.Elapsed;
if (refreshed.Code != 0 || stale.Code == 0 || !stale.Output.Contains("Client/Body.lean", StringComparison.Ordinal))
    throw new InvalidOperationException("A rebuilt assembly did not reach the proof's helper after a refresh: " +
        refreshed.Output + "\n" + stale.Output);
if (KeyOf(refreshed.Output) != key)
    throw new InvalidOperationException("A rebuild changed the module name of the same method.");
var changedLength = CodeLength(key);
if (changedLength == codeLength)
    throw new InvalidOperationException("The refreshed extraction kept the old method body.");
WriteBody(changedLength);
Edit(proof, $"= {codeLength} :=", $"= {changedLength} :=");
goals = CheckedProof();
if (!goals.Contains($"⊢ Extracted.method0.code.length = {changedLength}", StringComparison.Ordinal))
    throw new InvalidOperationException("The goals did not follow the rebuilt method: " + goals);
Console.WriteLine($"PASS a C# rebuild refreshes the extraction in place: build {rebuildTime.TotalSeconds:F1}s, " +
    $"workspace {refreshTime.TotalSeconds:F1}s, stale helper reported in {checkTime.TotalSeconds:F1}s");

Console.WriteLine("Verifying the same proof files through fresh hermetic verification");
var output = Path.Combine(root, "Verification");
string[] extract = [.. cli, "extract", assembly, method, output, "scalar", "--assume-initialized", initializedType];
string[] verify = [.. cli, "verify", output, "--proof", proof, "--proof-root", package,
    "--theorem", "WorkspaceProof.selectedMethod"];
Run(extract);
Run([.. verify, "--fresh"]);
var report = JsonSerializer.Deserialize<JsonElement>(File.ReadAllText(Path.Combine(output, "verified.json")));
if (!report.GetProperty("extractionAudit").GetString()!.Contains("Extracted.translation_valid", StringComparison.Ordinal) ||
    report.GetProperty("libraryBuild").GetString() == "consumer-proof-cache")
    throw new InvalidOperationException("Workspace proof did not pass ordinary fresh extraction audit and hermetic verification.");
// Verification never reads the editor's sources: a forged editor module changes nothing it certifies.
File.AppendAllText(Path.Combine(editor, "Extracted", key + ".lean"), "\ntheorem forged : False := sorry\n");
Run(verify);
var forgedReport = JsonSerializer.Deserialize<JsonElement>(File.ReadAllText(Path.Combine(output, "verified.json")));
if (forgedReport.GetProperty("identitySha256").GetString() != report.GetProperty("identitySha256").GetString() ||
    forgedReport.GetProperty("inputs").EnumerateObject().Any(input =>
        input.Name.Replace('\\', '/').Contains("/.lake/leancil/", StringComparison.Ordinal)))
    throw new InvalidOperationException("Verification read the editor's Extracted module.");
File.AppendAllText(Path.Combine(output, "Extracted.lean"), "\n-- changed after extraction\n");
var tampered = Execute(verify);
if (tampered.Code == 0 || !tampered.Output.Contains("differs from regenerated CIL", StringComparison.Ordinal) ||
    File.Exists(Path.Combine(output, "verified.json")))
    throw new InvalidOperationException("Verification accepted a tampered extraction: " + tampered.Output);
Run(extract);
Run(command);
CheckedProof();
Console.WriteLine("PASS the same files verify fresh, ignore forged editor sources and reject a tampered extraction");

// After a rebuild verify extracts again from the recorded settings; the stale helper then fails as in the editor.
Rebuild(unshiftedBody, shiftedBody);
var reextracted = Execute(verify);
if (reextracted.Code == 0 || !reextracted.Output.Contains("Re-extracted", StringComparison.Ordinal) ||
    !reextracted.Output.Contains("Body.lean", StringComparison.Ordinal))
    throw new InvalidOperationException("verify did not re-extract the rebuilt assembly: " + reextracted.Output);
WriteBody(codeLength);
Edit(proof, $"= {changedLength} :=", $"= {codeLength} :=");
var current = Run(verify);
if (current.Contains("Re-extracted", StringComparison.Ordinal) ||
    !current.Contains("Verified:", StringComparison.Ordinal))
    throw new InvalidOperationException("verify re-extracted an artifact that matched the assembly: " + current);
var mismatched = Path.Combine(package, "Mismatched.lean");
File.WriteAllText(mismatched, "import Extracted.Wide_get_IsZeroOrOne_00000000\ntheorem other : True := trivial\n");
var foreign = Execute([.. cli, "verify", output, "--proof", mismatched, "--proof-root", package, "--theorem", "other"]);
File.Delete(mismatched);
if (foreign.Code == 0 || !foreign.Output.Contains("names another extraction", StringComparison.Ordinal) ||
    !foreign.Output.Contains("Extracted." + key, StringComparison.Ordinal))
    throw new InvalidOperationException("Verification accepted a key of another extraction: " + foreign.Output);
Run(command);
CheckedProof();
Console.WriteLine("PASS verify re-extracts a rebuilt assembly from its recorded settings and rejects a proof " +
    "importing another extraction's module");

var pdb = Path.ChangeExtension(assembly, ".pdb");
void WithoutPdb(Action check)
{
    var saved = File.ReadAllBytes(pdb);
    try
    {
        File.Delete(pdb);
        check();
    }
    finally { File.WriteAllBytes(pdb, saved); }
}

static void ExpectOnlyCode(string build, string id)
{
    var code = Path.Combine(build, "lib", "lean", "Extracted", id + ".olean");
    if (!File.Exists(code) || Directory.EnumerateFiles(build, id + ".*", SearchOption.AllDirectories)
        .Any(path => Path.GetFileName(Path.GetDirectoryName(path)) == "ExtractedSymbols"))
        throw new InvalidOperationException($"Expected code and no symbol outputs for {id} in {build}");
}

void CheckEditorRepair(string packageRoot, string build)
{
    string[] once = [.. cli, "watch", packageRoot, "--once", "--format", "json"];
    Run(once);
    var selections = Path.Combine(packageRoot, ".lake", "leancil", "selections");
    var certificates = Directory.EnumerateFiles(selections, "verified.json", SearchOption.AllDirectories)
        .ToDictionary(path => path, path => (Sha(path), File.GetLastWriteTimeUtc(path)));
    var compiled = Path.Combine(build, "lib", "lean", "Extracted", key + ".olean");
    File.Delete(compiled);
    var cycle = Execute(once);
    if (cycle.Code != 0 || !File.Exists(compiled) || !File.Exists(Path.ChangeExtension(compiled, ".ilean")))
        throw new InvalidOperationException($"Watch did not repair the editor import in {build}: {cycle.Output}");
    var report = JsonSerializer.Deserialize<JsonElement>(cycle.Stdout);
    if (!Refreshed(report).SequenceEqual(["Extracted." + key]) ||
        report.GetProperty("results").EnumerateArray().Any(result => result.GetProperty("rechecked").GetBoolean()) ||
        certificates.Any(pair => pair.Value != (Sha(pair.Key), File.GetLastWriteTimeUtc(pair.Key))))
        throw new InvalidOperationException("Repair changed an unrelated module or verification: " + report);
}

WithoutPdb(() =>
{
    Run(command);
    ExpectOnlyCode(editorBuild, key);
    // A plain Lean process can still import a compiled module when its source is gone.
    var cached = Execute(["lake", "env", "lean", helper], package);
    if (cached.Code == 0 || !cached.Output.Contains("ExtractedSymbols", StringComparison.Ordinal))
        throw new InvalidOperationException("Lean could still import the old PDB names: " + cached.Output);
    var withoutSymbols = CheckProof(proof);
    if (File.Exists(Path.Combine(editor, "ExtractedSymbols", key + ".lean")) || withoutSymbols.Code == 0 ||
        !withoutSymbols.Output.Contains("ExtractedSymbols", StringComparison.Ordinal))
        throw new InvalidOperationException("A missing PDB left stale editor symbols: " + withoutSymbols.Output);
});
Run(command);
Run(["lake", "env", "lean", helper], package);
CheckedProof();
Console.WriteLine("PASS a missing PDB removes ExtractedSymbols instead of keeping names of an older build");

void Reject(string[] arguments, string marker)
{
    var result = Execute(arguments);
    if (result.Code == 0 || !result.Output.Contains(marker, StringComparison.Ordinal))
        throw new InvalidOperationException("Expected the workspace command to reject with '" + marker + "': " +
            result.Output);
}

var shadow = Path.Combine(package, "Client", "ExtractedSymbols.lean");
File.WriteAllText(shadow, "def forged : Nat := 0\n");
try { Reject(command, "reserved for the extractions leancil workspace generates"); }
finally { File.Delete(shadow); }
var keyedShadow = Path.Combine(package, "Extracted", key + ".lean");
Directory.CreateDirectory(Path.GetDirectoryName(keyedShadow)!);
File.WriteAllText(keyedShadow, "def forged : Nat := 0\n");
try { Reject(command, "reserved for the extractions leancil workspace generates"); }
finally { Directory.Delete(Path.GetDirectoryName(keyedShadow)!, true); }
// The tool shows a path under the directory it runs in relative to it.
string Shown(string path) => Path.GetRelativePath(Environment.CurrentDirectory, path).Replace('\\', '/');
// A package that is not ready is refused with its cause and, on the `Next:` line, the fix.
void RejectWithFix(string[] arguments, string cause, string fix)
{
    var result = Execute(arguments);
    var text = result.Stderr.ReplaceLineEndings("\n");
    var next = text.Split('\n').FirstOrDefault(line => line.StartsWith("  Next: ", StringComparison.Ordinal)) ?? "";
    if (result.Code == 0 || !text.Split('\n')[0].Contains(cause, StringComparison.Ordinal) ||
        !next.Contains(fix, StringComparison.Ordinal) || text.Contains("Could not find file") ||
        text.Contains("Check the diagnostic and the input paths"))
        throw new InvalidOperationException($"Expected `{cause}` with the fix `{fix}`:\n{result.Output}");
}
var nestedExtraction = Path.Combine(package, "out", "Wide");
Run([.. cli, "extract", assembly, method, nestedExtraction, "scalar", "--assume-initialized", initializedType]);
try
{
    RejectWithFix(command, $"The extraction directory {Shown(nestedExtraction)} is inside the proof package",
        $"Extract to a directory outside {Shown(package)} and delete {Shown(nestedExtraction)}");
}
finally { Directory.Delete(Path.Combine(package, "out"), true); }
foreach (var (name, lakefile, cause, fix) in new[]
    {
        ("Unresolved", true, "has no lake-manifest.json, so its leancil dependency is not resolved",
            "Run `lake update` in "),
        ("Bare", false, "is not a Lake package: it has no lakefile.toml or lakefile.lean",
            "omit --proof-root and leancil workspace generates a package beside the proof")
    })
{
    var unprepared = Path.Combine(root, name);
    Directory.CreateDirectory(unprepared);
    if (lakefile) File.Copy(Path.Combine(package, "lakefile.toml"), Path.Combine(unprepared, "lakefile.toml"));
    var unpreparedProof = Path.Combine(unprepared, "Proof.lean");
    File.WriteAllText(unpreparedProof, "import Extracted\n");
    RejectWithFix([.. cli, "workspace", assembly, method, "--profile", "scalar", "--proof", unpreparedProof,
        "--proof-root", unprepared, "--assume-initialized", initializedType],
        $"The proof root {Shown(unprepared)} {cause}", fix);
}
CheckedProof();
// Another profile of the same method is another extraction; it is added beside this one, not in its place.
var wideFiles = EditorFiles();
var wideAt = Directory.EnumerateFiles(editor, "*", SearchOption.AllDirectories)
    .ToDictionary(path => path, File.GetLastWriteTimeUtc);
string[] otherProfileCommand = [.. command];
otherProfileCommand[Array.IndexOf(otherProfileCommand, "scalar")] = "arm64-advsimd";
var otherProfile = Run(otherProfileCommand);
var otherKey = KeyOf(otherProfile);
if (otherKey == key || !otherProfile.Contains("1 other method extraction", StringComparison.Ordinal) ||
    !File.Exists(Path.Combine(editor, "Extracted", otherKey + ".lean")) ||
    wideAt.Any(entry => File.GetLastWriteTimeUtc(entry.Key) != entry.Value))
    throw new InvalidOperationException("A second selection replaced or touched the first: " + otherProfile);
CheckedProof();
// Dropping a selection takes its modules and Lake outputs and leaves the other method's files and build alone.
var otherCompiled = Path.Combine(compiledModules, "Extracted", otherKey + ".olean");
if (!File.Exists(otherCompiled)) throw new InvalidOperationException("The other selection was not built.");
var wideBuilt = Directory.EnumerateFiles(compiledModules, key + ".*", SearchOption.AllDirectories)
    .ToDictionary(path => path, File.GetLastWriteTimeUtc);
Reject([.. cli, "workspace", "--remove", method, "--proof-root", package], "names 2 selections");
Reject([.. cli, "workspace", "--remove", "Wide_get_IsZeroOrOne_00000000", "--proof-root", package],
    "No recorded selection matches");
var removed = Run([.. cli, "workspace", "--remove", method, "--profile", "arm64-advsimd", "--proof-root", package]);
var removedProbe = Path.Combine(package, "Removed.lean");
File.WriteAllText(removedProbe, $"import Extracted.{otherKey}\n");
var removedCheck = CheckProof(removedProbe);
File.Delete(removedProbe);
if (!removed.Contains("Removed editor extraction " + otherKey, StringComparison.Ordinal) ||
    !EditorFiles().SequenceEqual(wideFiles) || File.Exists(otherCompiled) || removedCheck.Code == 0 ||
    wideAt.Any(entry => File.GetLastWriteTimeUtc(entry.Key) != entry.Value) ||
    wideBuilt.Any(entry => File.GetLastWriteTimeUtc(entry.Key) != entry.Value))
    throw new InvalidOperationException("Removing the other selection left files behind or touched the first: " +
        removed + string.Join(", ", EditorFiles()) + removedCheck.Output);
CheckedProof();
// Lake applies whatever overrides a package holds; another tool's are neither merged nor replaced.
var packageOverrides = Path.Combine(package, ".lake", "package-overrides.json");
var writtenOverrides = File.ReadAllText(packageOverrides);
File.WriteAllText(packageOverrides, """{"version": "1.1.0", "packages": []}""");
Reject(command, "already holds package overrides");
File.WriteAllText(packageOverrides, writtenOverrides);
CheckedProof();
var olderRevision = Run(["git", "rev-parse", "HEAD^"], framework).Trim();
try
{
    Run(["git", "update-ref", "HEAD", olderRevision], framework);
    Reject(command, "dependency revision differs");
}
finally { Run(["git", "update-ref", "HEAD", revision], framework); }
// Exercise the framework actually used by the tool without mutating the running checkout.
var toolCopy = Path.Combine(root, "Tool");
var toolSource = Path.GetDirectoryName(ExtractorPath)!;
foreach (var source in Directory.EnumerateFiles(toolSource, "*", SearchOption.AllDirectories))
{
    var destination = Path.Combine(toolCopy, Path.GetRelativePath(toolSource, source));
    Directory.CreateDirectory(Path.GetDirectoryName(destination)!);
    File.Copy(source, destination);
}
File.AppendAllText(Path.Combine(toolCopy, "verification", "CIL", "ProfileEquivalence.lean"), "\n-- other framework\n");
Reject(["dotnet", Path.Combine(toolCopy, Path.GetFileName(ExtractorPath)), .. command[2..]],
    "differ from the verifier's bundled framework");
Console.WriteLine("PASS reserved sources, other frameworks and moved dependency revisions are rejected; another " +
    "profile is a second extraction beside the first, and removing it leaves the first untouched");

void CheckCheckoutTheorem(string checkout, string file, string[] open)
{
    var editorRoot = Path.Combine(checkout, ".lake", "leancil");
    var records = Path.Combine(editorRoot, "selections", key, "proofs");
    JsonElement Watch(string status, bool rechecked = true)
    {
        var cycle = Execute([.. cli, "watch", checkout, "--once", "--format", "json"]);
        var result = JsonSerializer.Deserialize<JsonElement>(cycle.Stdout).GetProperty("results").EnumerateArray()
            .Single(item => item.GetProperty("proof").GetString() == Path.GetFileName(file));
        var certified = Directory.EnumerateFiles(records, "verified.json", SearchOption.AllDirectories).Any();
        var success = status == "verified";
        if ((cycle.Code == 0) != success || certified != success ||
            result.GetProperty("status").GetString() != status ||
            result.GetProperty("rechecked").GetBoolean() != rechecked)
            throw new InvalidOperationException($"Expected {status} and certificate={success}: " + cycle.Output);
        return result;
    }
    void RequireAdvice(string reason)
    {
        var message = Watch("failed").GetProperty("message").GetString();
        var repeated = Watch("failed", rechecked: false).GetProperty("message").GetString();
        if (message?.Contains(reason, StringComparison.Ordinal) != true || repeated != message)
            throw new InvalidOperationException("Watch did not keep the failure advice about " + reason);
    }

    var proof = $"""
        import Extracted.{key}
        theorem checkoutProbe : Extracted.program.length = 1 := rfl
        #print axioms checkoutProbe
        """;
    File.WriteAllText(file, proof);
    Run([.. open, "--theorem", "checkoutProbe"]);
    Watch("verified");
    Watch("verified", rechecked: false);

    // Even an unchanged proof must stop using the consumer root saved in a watch-owned extraction.
    var settings = Directory.EnumerateFiles(records, "verification.json", SearchOption.AllDirectories).Single();
    var directory = Path.GetDirectoryName(settings)!;
    var saved = JsonSerializer.Serialize(new
    {
        schema = 1, proof = Path.GetRelativePath(directory, file), theorem = "checkoutProbe",
        proofRoot = Path.GetRelativePath(directory, checkout)
    });
    File.WriteAllText(settings, saved);
    var outside = Path.Combine(checkout, "verification.json");
    File.WriteAllText(outside, saved);
    Watch("verified");
    if (JsonSerializer.Deserialize<JsonElement>(File.ReadAllText(settings)).GetProperty("proofRoot")
            .ValueKind != JsonValueKind.Null || File.ReadAllText(outside) != saved)
        throw new InvalidOperationException("The watch settings kept a consumer root or changed unrelated settings.");

    var generated = Path.Combine(editorRoot, "Extracted", key + ".lean");
    var original = Sha(generated);
    File.AppendAllText(generated, "\ndef forgedEditor : Nat := 0\n");
    File.WriteAllText(file, proof + "\n#check forgedEditor\n");
    var failed = Watch("failed");
    if (Sha(generated) != original || !failed.GetProperty("report").GetRawText().Contains("forgedEditor"))
        throw new InvalidOperationException("Watch trusted a forged checkout editor module.");
    File.WriteAllText(Path.Combine(checkout, "CheckoutHelper.lean"), "def extra : Nat := 0\n");
    File.WriteAllText(file, "import CheckoutHelper\n" + proof);
    RequireAdvice("CheckoutHelper");
    File.WriteAllText(file, proof);
    Watch("verified");

    const string framework = "CIL/ProfileEquivalence.lean";
    var source = Path.Combine(checkout, framework);
    File.AppendAllText(source, "\n-- local edit outside the proof's direct imports\n");
    RequireAdvice(framework);
    File.Copy(At(framework), source, true);
    Watch("verified");

    // A package error can end the cycle before watch visits any proof.
    void RejectConfiguration(string name, string diagnostic)
    {
        var cycle = Execute([.. cli, "watch", checkout, "--once", "--format", "json"]);
        if (cycle.Code == 0 || !cycle.Output.Contains(diagnostic, StringComparison.Ordinal) ||
            File.Exists(Path.Combine(directory, "watch.json")) ||
            File.Exists(Path.Combine(directory, "verified.json")) ||
            File.ReadAllText(outside) != saved)
            throw new InvalidOperationException($"Watch kept stale results after changing {name}: {cycle.Output}");
        File.Copy(At(name), Path.Combine(checkout, name), true);
        Watch("verified");
    }
    Edit(Path.Combine(checkout, "lakefile.toml"), "name = \"CIL\"",
        "name = \"CIL\"\nmoreLeanArgs = [\"-Dpp.all=true\"]");
    RejectConfiguration("lakefile.toml", "framework configuration in lakefile.toml differs");
    Edit(Path.Combine(checkout, "lake-manifest.json"), ".lake/packages", ".lake/other-packages");
    RejectConfiguration("lake-manifest.json", "framework configuration in lake-manifest.json differs");
    File.WriteAllText(Path.Combine(checkout, "lean-toolchain"), "other-toolchain\n");
    RejectConfiguration("lean-toolchain", "toolchains differ");
    Console.WriteLine("PASS checkout watch verifies single-file proofs and invalidates stale certificates");
}

// The tool stays fixed while a contributor edits the framework that holds the proof.
void CheckCheckout(string checkout, string certified, Action<string> requireUnwritten)
{
    foreach (var name in CommonInputs(libraryOnly: true).Keys)
    {
        var destination = Path.Combine(checkout, name);
        Directory.CreateDirectory(Path.GetDirectoryName(destination)!);
        File.Copy(At(name), destination);
    }
    var checkoutProof = Path.Combine(checkout, "Proof.lean");
    File.WriteAllText(checkoutProof,
        $"import Extracted.{key}\nimport ExtractedSymbols.{key}\n#check Extracted.program\n");
    string[] open = [.. cli, "workspace", assembly, method, "--profile", "scalar", "--proof", checkoutProof,
        "--assume-initialized", initializedType];
    var view = Path.Combine(checkout, ".lake", "leancil-editor");
    var selections = new List<string> { key };
    const string entry = "CIL/Runtime/ProgramEntry";
    void CheckEditor(string source)
    {
        var setup = Execute(["lake", "setup-file", checkoutProof], view);
        if (setup.Code != 0) throw new InvalidOperationException("Editor setup failed: " + setup.Output);
        var artifact = JsonSerializer.Deserialize<JsonElement>(setup.Stdout).GetProperty("importArts")
            .GetProperty(entry.Replace('/', '.'))[0][0].GetString()!;
        if (!SamePath(artifact, Path.Combine(source, ".lake", "build", "lib", "lean", entry + ".olean")))
            throw new InvalidOperationException("The editor resolved the wrong framework: " + artifact);
    }
    (DateTime Built, string Trace) Compiled(string selection)
    {
        var compiled = Path.Combine(view, ".lake", "build", "lib", "lean", "Extracted", selection + ".olean");
        return (File.GetLastWriteTimeUtc(compiled), Sha(Path.ChangeExtension(compiled, ".trace")));
    }
    void WatchUnchanged(string source, bool rebuild = true)
    {
        var before = selections.ToDictionary(selection => selection, Compiled);
        var cycle = Execute([.. cli, "watch", checkout, "--once", "--format", "json"]);
        if (cycle.Code != 0 || JsonSerializer.Deserialize<JsonElement>(cycle.Stdout)
                .GetProperty("refreshed").GetArrayLength() != 0)
            throw new InvalidOperationException("A framework edit changed the extraction: " + cycle.Output);
        // setup-file can itself rebuild a stale extraction, so inspect the compiled module first.
        if (before.Any(pair => (pair.Value != Compiled(pair.Key)) != rebuild) ||
            !rebuild && cycle.Stderr.Contains("Building the framework", StringComparison.Ordinal))
            throw new InvalidOperationException("Unexpected editor rebuild during watch: " + cycle.Output);
        CheckEditor(source);
    }
    var opened = Run(open);
    if (KeyOf(opened) != key || !opened.Contains("leancil-editor", StringComparison.Ordinal))
        throw new InvalidOperationException("The checkout did not name its editor package: " + opened);
    RequirePinned(view);
    Run(["lake", "lean", checkoutProof], view);
    CheckEditor(certified);
    var outputs = Directory.EnumerateFiles(checkout, "*.olean", SearchOption.AllDirectories)
        .Select(path => Path.GetFileName(Path.GetDirectoryName(path))).Order(StringComparer.Ordinal);
    if (!outputs.SequenceEqual(["Extracted", "ExtractedSymbols"]))
        throw new InvalidOperationException("Unexpected checkout modules: " + string.Join(", ", outputs));
    requireUnwritten("opening a matching checkout");

    var otherProof = Path.Combine(checkout, "Other.lean");
    File.WriteAllText(otherProof, "-- second selection\n");
    // An `init` accessor returns `void modreq(IsExternalInit)`, so its entry holds a `(` before its name.
    selections.Add(KeyOf(Run([.. cli, "workspace", assembly, "Workspace.Settings::set_Limit(ulong)", "--profile",
        "scalar", "--proof", otherProof])));
    var edited = Path.Combine(checkout, entry + ".lean");
    File.AppendAllText(edited, "\n-- contributor edit\n");
    var local = Run(open);
    if (!local.Contains("in place because " + entry + ".lean differs", StringComparison.Ordinal) ||
        !File.Exists(Path.Combine(checkout, ".lake", "build", "lib", "lean", entry + ".olean")))
        throw new InvalidOperationException("The checkout did not explain and build the edited module: " + local);
    CheckEditor(checkout);
    requireUnwritten("building a checkout with a framework edit");

    // Reverting the edit must put the cache back on the editor path despite a local build still on disk.
    File.Copy(At(entry + ".lean"), edited, true);
    Run(open);
    CheckEditor(certified);
    File.AppendAllText(edited, "\ndef checkoutWatchValue : Nat := 1\n");
    WatchUnchanged(checkout);
    WatchUnchanged(checkout, rebuild: false);
    Edit(edited, "checkoutWatchValue : Nat := 1", "checkoutWatchValue : Nat := 2");
    WatchUnchanged(checkout);
    File.Copy(At(entry + ".lean"), edited, true);
    WatchUnchanged(certified);
    var binding = Path.Combine(checkout, "StrictBinding", "WorkspaceOnly.lean");
    File.WriteAllText(binding, "-- added binding module\n");
    if (!Run(open).Contains("StrictBinding/WorkspaceOnly.lean differs", StringComparison.Ordinal))
        throw new InvalidOperationException("An added binding module did not change the editor framework.");
    CheckEditor(checkout);
    File.Delete(binding);
    Run(open);
    CheckEditor(certified);
    CheckCheckoutTheorem(checkout, checkoutProof, open);
    requireUnwritten("returning to the certified library");
    // A previous `lake lean` in the checkout can leave its own copy outside the editor package.
    var viewBuild = Path.Combine(view, ".lake", "build");
    var checkoutBuild = Path.Combine(checkout, ".lake", "build");
    foreach (var output in Directory.EnumerateFiles(viewBuild, key + ".*", SearchOption.AllDirectories))
    {
        var copy = Path.Combine(checkoutBuild, Path.GetRelativePath(viewBuild, output));
        Directory.CreateDirectory(Path.GetDirectoryName(copy)!);
        File.Copy(output, copy, overwrite: true);
    }
    CheckEditorRepair(checkout, viewBuild);
    WithoutPdb(() =>
    {
        Run(open);
        ExpectOnlyCode(viewBuild, key);
        ExpectOnlyCode(checkoutBuild, key);
        if (!File.Exists(Path.Combine(viewBuild, "lib", "lean", "ExtractedSymbols", selections[1] + ".olean")))
            throw new InvalidOperationException("Refreshing one selection removed another method's symbols.");
    });
    Run([.. cli, "workspace", "--remove", key, "--proof-root", checkout]);
    if (Directory.EnumerateFiles(checkoutBuild, key + ".*", SearchOption.AllDirectories).Any() ||
        Directory.EnumerateFiles(view, key + ".*", SearchOption.AllDirectories).Any() ||
        new[] { "lakefile.toml", "lake-manifest.json", "lean-toolchain" }.Any(name =>
            Sha(At(name)) != Sha(Path.Combine(checkout, name))))
        throw new InvalidOperationException("Removing a checkout selection left outputs or changed package inputs.");
    var lakefile = Path.Combine(checkout, "lakefile.toml");
    Edit(lakefile, "name = \"CIL\"", "name = \"CIL\"\nmoreLeanArgs = [\"-Dpp.universes=true\"]");
    Reject(open, "framework configuration in lakefile.toml differs");
    File.Copy(At("lakefile.toml"), lakefile, true);
    var manifest = Path.Combine(checkout, "lake-manifest.json");
    Edit(manifest, ".lake/packages", ".lake/other-packages");
    Reject(open, "framework configuration in lake-manifest.json differs");
    File.Copy(At("lake-manifest.json"), manifest, true);
    File.WriteAllText(Path.Combine(checkout, "lean-toolchain"), "other-toolchain\n");
    Reject(open, "toolchains differ");
    Console.WriteLine("PASS the checkout editor uses the certified library except while framework sources differ");
}

// A scratch proof has no Lake package above it; the temp directory keeps the checkout's lakefile out of reach.
var standalone = Path.Combine(Path.GetTempPath(), "leancil-standalone-" + Guid.NewGuid().ToString("N"));
Directory.CreateDirectory(standalone);
// Opening must not depend on the author's git setup: with signing required and no signer, any commit fails.
var signingConfig = Path.Combine(standalone, "signing.gitconfig");
File.WriteAllText(signingConfig, "[commit]\n\tgpgsign = true\n[gpg]\n\tprogram = leancil-missing-signer\n");
var globalConfig = Environment.GetEnvironmentVariable("GIT_CONFIG_GLOBAL");
Environment.SetEnvironmentVariable("GIT_CONFIG_GLOBAL", signingConfig);
try
{
    var scratchProof = Path.Combine(standalone, "Scratch.lean");
    File.WriteAllText(scratchProof, "-- written once the module name is known\n");
    string[] open = [.. cli, "workspace", assembly, method, "--profile", "scalar", "--proof", scratchProof,
        "--assume-initialized", initializedType];
    WithoutPdb(() =>
    {
        var opened = Run(open);
        if (!opened.Contains("Created a Lake package beside the proof", StringComparison.Ordinal) ||
            !File.Exists(Path.Combine(standalone, "lakefile.toml")) || KeyOf(opened) != key)
            throw new InvalidOperationException("A standalone proof did not get a package beside it: " + opened);
        ExpectOnlyCode(Path.Combine(standalone, ".lake", "build"), key);
        CheckEditorRepair(standalone, Path.Combine(standalone, ".lake", "build"));
        Run([.. cli, "workspace", "--remove", key, "--proof-root", standalone]);
    });
    Run(open);
    File.WriteAllText(scratchProof, $"""
        import Extracted.{key}
        import ExtractedSymbols.{key}
        theorem scratch : Extracted.program.length = 1 := rfl
        #print axioms scratch
        """);
    if (Directory.EnumerateDirectories(standalone, ".git", SearchOption.AllDirectories).Any())
        throw new InvalidOperationException("A standalone workspace created a git repository.");
    // The package requires the certified library where it is, so a second framework build on disk, or a copy
    // of its sources, would show up as package files.
    var certified = WorkspaceSource.Match(File.ReadAllText(Path.Combine(standalone, ".lake", "leancil-framework",
        "lakefile.toml"))).Groups[1].Value;
    var packageFiles = Directory.EnumerateFiles(standalone, "*", SearchOption.AllDirectories).ToArray();
    const long largestScratchPackage = 16 * 1024 * 1024;
    if (!File.Exists(Path.Combine(certified, ".lake", "build", "lib", "lean", "CIL.olean")) ||
        packageFiles.Any(path => Path.GetRelativePath(standalone, path).Split('/', '\\').Contains("CIL")) ||
        packageFiles.Sum(path => new FileInfo(path).Length) > largestScratchPackage)
        throw new InvalidOperationException("A standalone package holds framework sources or a framework build " +
            "instead of requiring the certified library at " + certified);
    RequirePinned(standalone);
    // Lake rebuilds a required module it finds stale in place; a certified library is never written.
    var certifiedFiles = CacheFiles(certified);
    var certifiedStamps = FileStamps(certified);
    void RequireCertifiedUnwritten(string after)
    {
        if (!Same(certifiedStamps, FileStamps(certified)) || !Same(certifiedFiles, CacheFiles(certified)))
            throw new InvalidOperationException("The certified library changed after " + after + ": " + certified);
    }
    // Lake lists a source directory once per library, so test libraries would crowd LEAN_SRC_PATH toward
    // Lean's Windows environment limit; the package adds one each for CIL, StrictBinding and the editor library.
    var sourcePath = Run(["lake", "env"], standalone).Split('\n', StringSplitOptions.TrimEntries)
        .Single(line => line.StartsWith("LEAN_SRC_PATH=", StringComparison.Ordinal))["LEAN_SRC_PATH=".Length..];
    string[] expectedSources = [Path.GetFullPath(certified),
        Path.GetFullPath(Path.Combine(standalone, ".lake", "leancil"))];
    var packageSources = sourcePath.Split(Path.PathSeparator, StringSplitOptions.RemoveEmptyEntries)
        .Select(Path.GetFullPath).Where(entry => expectedSources.Any(expected =>
            entry.StartsWith(expected, StringComparison.OrdinalIgnoreCase))).ToArray();
    if (packageSources.Length != 3)
        throw new InvalidOperationException($"The package adds {packageSources.Length} source directories " +
            "to LEAN_SRC_PATH instead of one each for CIL, StrictBinding and the editor library: " + sourcePath);
    Run(["lake", "lean", scratchProof], standalone);
    // What an editor does on opening the file and what a user may run in the package.
    Run(["lake", "setup-file", scratchProof], standalone);
    Run(["lake", "build"], standalone);
    RequireCertifiedUnwritten("checking the proof in the package");
    var checkout = Path.Combine(root, "Checkout");
    try { CheckCheckout(checkout, certified, RequireCertifiedUnwritten); }
    finally { if (Directory.Exists(checkout)) Directory.Delete(checkout, true); }
    // The library is required by path, which certification never accepts in place of a pinned revision.
    var unpinned = Execute([.. cli, "verify", output, "--proof", scratchProof, "--proof-root", standalone,
        "--theorem", "scratch"]);
    if (unpinned.Code == 0 || !unpinned.Output.Contains("must be git packages pinned", StringComparison.Ordinal))
        throw new InvalidOperationException("Verification accepted an unpinned framework dependency: " +
            unpinned.Output);
    // Single-file verification resolves the keyed import to the extraction it checks; a new output has no
    // saved package root.
    var singleOutput = Path.Combine(root, "Single");
    Run([.. cli, "extract", assembly, method, singleOutput, "scalar", "--assume-initialized", initializedType]);
    var single = Run([.. cli, "verify", singleOutput, "--proof", scratchProof, "--theorem", "scratch"]);
    if (!single.Contains("Verified: scratch", StringComparison.Ordinal))
        throw new InvalidOperationException("A keyed single-file proof did not verify: " + single);
    File.AppendAllText(scratchProof, "\ntheorem edited : Extracted.program.length = 1 := scratch\n");
    var reopened = Run(open);
    if (reopened.Contains("Created a Lake package", StringComparison.Ordinal))
        throw new InvalidOperationException("Re-running regenerated the standalone package: " + reopened);
    Run(["lake", "lean", scratchProof], standalone);
    RequireCertifiedUnwritten("verifying and refreshing the package");
}
finally
{
    Environment.SetEnvironmentVariable("GIT_CONFIG_GLOBAL", globalConfig);
    Directory.Delete(standalone, true);
}
Console.WriteLine("PASS a standalone proof gets a package beside it without git commits, a pinned framework or a " +
    "framework build of its own, leaves the certified library unwritten, verifies as a single file and " +
    "refreshes on re-run");

// A closure entry serves one proof whose imports are the extraction and framework modules. A full audit,
// contract imports and any other import need the whole library, and so does every caller that asks for none.
{
    var identity = ExtractionIdentity.Read(output);
    string[]? Roots(Program program, string source, ExtractionIdentity extraction)
    {
        using (program) return program.ClosureRoots(source, output, null, extraction);
    }
    const string plainProof = "import Extracted\n";
    if (Roots(new() { importClosureFirst = true }, plainProof, identity) is not { Length: > 0 } ||
        Roots(new(), plainProof, identity) is not null ||
        Roots(new() { importClosureFirst = true, forceFullVerification = true }, plainProof, identity) is not null ||
        Roots(new() { importClosureFirst = true }, plainProof + "import Client.Support\n", identity) is not null ||
        Roots(new() { importClosureFirst = true }, plainProof, identity with
            { Sources = new(StringComparer.Ordinal) { ["Imported"] = "interface" } }) is not null)
        throw new InvalidOperationException("A proof that needs the whole library was offered a closure entry.");
    Console.WriteLine("PASS a full audit, contract imports and a package import are never offered a closure entry");
}
Console.WriteLine("Watching three methods in one package");
var twiceProof = Path.Combine(package, "TwiceProof.lean");
File.WriteAllText(twiceProof, "-- written once the module name is known\n");
var twiceKey = KeyOf(Run([.. cli, "workspace", assembly, twiceMethod, "--profile", "scalar", "--proof", twiceProof,
    "--theorem", "TwiceProof.length"]));
var thriceProof = Path.Combine(package, "ThriceProof.lean");
File.WriteAllText(thriceProof, "-- written once the module name is known\n");
// Two selections can spell the same Windows drive differently from each other or the scratch directory.
var alternate = assembly;
if (OperatingSystem.IsWindows() && assembly[1] == ':')
{
    var drive = char.IsUpper(assembly[0]) ? char.ToLowerInvariant(assembly[0]) : char.ToUpperInvariant(assembly[0]);
    alternate = drive + assembly[1..];
}
var thriceKey = KeyOf(Run([.. cli, "workspace", alternate, "Workspace.Third::Thrice(ulong)",
    "--profile", "scalar", "--proof", thriceProof, "--theorem", "ThriceProof.length"]));
File.WriteAllText(thriceProof, $"""
import Extracted.{thriceKey}
namespace ThriceProof
theorem length : Extracted.method0.code.length = {CodeLength(thriceKey)} := by decide
#print axioms length
end ThriceProof
""");
void WriteTwiceProof(int length) => File.WriteAllText(twiceProof, $"""
import Extracted.{twiceKey}
namespace TwiceProof
theorem length : Extracted.method0.code.length = {length} := by decide
#print axioms length
end TwiceProof
""");
var twiceLength = CodeLength(twiceKey);
WriteTwiceProof(twiceLength);
// Both proofs are open at once: each checks in place against its own method's extraction.
CheckedProof();
if (CheckProof(twiceProof).Code != 0) throw new InvalidOperationException("The second proof does not check in place.");
if (CheckProof(thriceProof).Code != 0) throw new InvalidOperationException("The third proof does not check in place.");

string[] watch = [.. cli, "watch", package, "--project", project, "--format", "json"];
// Scratch extractions on the package's drive, as on a single-drive machine, so a path recorded relative to one
// cannot resolve from the directory a proof is verified in; kept short for Lean's Windows path limit.
var watchTemp = At("artifacts/t-" + Guid.NewGuid().ToString("N")[..8]);
Directory.CreateDirectory(watchTemp);
var watchEnvironment = new Dictionary<string, string>
{
    ["TMP"] = watchTemp, ["TEMP"] = watchTemp, ["TMPDIR"] = watchTemp
};
(JsonElement Cycle, TimeSpan Elapsed) WatchOnce(bool passes, string? lockedFile = null)
{
    var started = Stopwatch.StartNew();
    var result = Execute([.. watch, "--once"], environment: watchEnvironment);
    if (lockedFile is not null && !result.Stderr.Contains(Path.GetFileName(lockedFile), StringComparison.Ordinal))
        throw new InvalidOperationException("Watch did not report the locked file: " + result.Stderr);
    var line = result.Stdout.Split('\n').LastOrDefault(text => text.StartsWith('{'))
        ?? throw new InvalidOperationException("watch printed no cycle: " + result.Output);
    var cycle = JsonSerializer.Deserialize<JsonElement>(line);
    if ((result.Code == 0) != passes || cycle.GetProperty("passed").GetBoolean() != passes)
        throw new InvalidOperationException($"watch {(passes ? "failed" : "passed")} unexpectedly: " + result.Output);
    return (cycle, started.Elapsed);
}
JsonElement Outcome(JsonElement cycle, string file) => cycle.GetProperty("results").EnumerateArray()
    .Single(result => result.GetProperty("proof").GetString() == file);
void Expect(JsonElement cycle, string file, string status, bool rechecked)
{
    var outcome = Outcome(cycle, file);
    if ((rechecked || status != "failed") && outcome.GetProperty("cachedFailures").ValueKind != JsonValueKind.Null)
        throw new InvalidOperationException("Watch retained diagnostics from an earlier failure: " + cycle);
    if (outcome.GetProperty("status").GetString() != status ||
        outcome.GetProperty("rechecked").GetBoolean() != rechecked)
        throw new InvalidOperationException($"Expected {file} {status} (rechecked {rechecked}): {cycle}");
}
string[] Refreshed(JsonElement cycle) =>
    [.. cycle.GetProperty("refreshed").EnumerateArray().Select(module => module.GetString()!)];
void ExpectSuperseded(JsonElement cycle)
{
    var results = cycle.GetProperty("results");
    if (cycle.GetProperty("passed").GetBoolean() || cycle.GetProperty("build").GetArrayLength() != 0 ||
        results.GetArrayLength() != 3 || results.EnumerateArray().Any(item =>
            item.GetProperty("status").GetString() != "stale"))
        throw new InvalidOperationException("A superseded cycle must report all three proofs stale: " + cycle);
}
// Every file of the first method's extraction: editor modules, Lake outputs and verification records.
Dictionary<string, (string Hash, DateTime Time)> WideSnapshot() =>
    new[] { Path.Combine(editor, "selections", key) }
        .SelectMany(directory => Directory.EnumerateFiles(directory, "*", SearchOption.AllDirectories))
        .Concat(new[] { "Extracted", "ExtractedSymbols" }.SelectMany(module => new[] { editor, compiledModules }
            .Select(directory => Path.Combine(directory, module)).Where(Directory.Exists)
            .SelectMany(directory => Directory.EnumerateFiles(directory, key + ".*"))))
        .ToDictionary(path => path, path => (Sha(path), File.GetLastWriteTimeUtc(path)));

var (first, firstTime) = WatchOnce(passes: true);
Expect(first, "Proof.lean", "verified", rechecked: true);
Expect(first, "TwiceProof.lean", "verified", rechecked: true);
Expect(first, "ThriceProof.lean", "verified", rechecked: true);
// Each proof has a private manifest. Its assembly path must resolve from the proof directory.
foreach (var identity in Directory.EnumerateFiles(Path.Combine(editor, "selections"), "identity.json",
             SearchOption.AllDirectories))
{
    var copy = Path.GetDirectoryName(identity)!;
    var recorded = JsonSerializer.Deserialize<JsonElement>(File.ReadAllText(identity)).GetProperty("assemblyPath")
        .GetString()!;
    if (Path.GetFullPath(ExtractionIdentity.Resolve(copy, recorded)) != Path.GetFullPath(assembly))
        throw new InvalidOperationException($"{identity} records {recorded}, which names no built assembly.");
}
foreach (var rooted in OperatingSystem.IsWindows() ? new[] { @"C:\x\y.dll", @"\\server\share\y.dll" } : ["/x/y.dll"])
    if (ExtractionIdentity.Resolve(editor, rooted) != rooted)
        throw new InvalidOperationException("A rooted assembly path resolved against the extraction: " + rooted);
var (quiet, quietTime) = WatchOnce(passes: true);
Expect(quiet, "Proof.lean", "verified", rechecked: false);
Expect(quiet, "TwiceProof.lean", "verified", rechecked: false);
Expect(quiet, "ThriceProof.lean", "verified", rechecked: false);
if (Refreshed(quiet).Length != 0) throw new InvalidOperationException("An unchanged build refreshed: " + quiet);
Console.WriteLine($"PASS watch verifies both proofs ({firstTime.TotalSeconds:F1}s), then reruns nothing when " +
    $"nothing changed ({quietTime.TotalSeconds:F1}s)");

var wideBefore = WideSnapshot();
if (!wideBefore.Keys.Any(path => Path.GetFileName(path) == "verified.json"))
    throw new InvalidOperationException("The first method's verification left no certificate.");
var originalAssembly = Path.Combine(watchTemp, "original.dll");
var originalSymbols = Path.Combine(watchTemp, "original.pdb");
var twiceModule = Path.Combine(editor, "Extracted", twiceKey + ".lean");
var originalTwice = Sha(twiceModule);
File.Copy(assembly, originalAssembly);
File.Copy(pdb, originalSymbols);
var twiceSymbols = Path.Combine(compiledModules, "ExtractedSymbols", twiceKey + ".olean");
File.Delete(twiceSymbols);
Edit(arith, twiceBody, changedTwiceBody);
var (edited, editedTime) = WatchOnce(passes: false);
// Exactly the edited method's extraction is refreshed and its proof rechecked; the other one is not touched.
if (!File.Exists(twiceSymbols) || !Refreshed(edited).Contains("ExtractedSymbols." + twiceKey) ||
    !Refreshed(edited).Contains("Extracted." + twiceKey) ||
    Refreshed(edited).Any(module => module.EndsWith("." + key, StringComparison.Ordinal) ||
        module.EndsWith("." + thriceKey, StringComparison.Ordinal)))
    throw new InvalidOperationException("The edit did not refresh exactly the edited method: " + edited);
Expect(edited, "TwiceProof.lean", "failed", rechecked: true);
Expect(edited, "Proof.lean", "verified", rechecked: false);
Expect(edited, "ThriceProof.lean", "verified", rechecked: false);
var failures = Outcome(edited, "TwiceProof.lean").GetProperty("report").GetProperty("failures");
var located = failures[0].GetProperty("source");
if (Path.GetFullPath(located.GetProperty("file").GetString()!) != Path.GetFullPath(twiceProof) ||
    located.GetProperty("line").GetInt32() != 3)
    throw new InvalidOperationException("The failure is not located at the proof's theorem: " + edited);
var (repeated, _) = WatchOnce(passes: false);
Expect(repeated, "TwiceProof.lean", "failed", rechecked: false);
var unchangedFailure = Outcome(repeated, "TwiceProof.lean");
if (unchangedFailure.GetProperty("report").ValueKind != JsonValueKind.Null ||
    !JsonElement.DeepEquals(failures, unchangedFailure.GetProperty("cachedFailures")))
    throw new InvalidOperationException("Watch lost or changed the unchanged proof's diagnostics: " + repeated);
var repeatedText = Execute([.. cli, "watch", package, "--once"], environment: watchEnvironment);
var location = $"TwiceProof.lean:3:{located.GetProperty("column")}: ";
var firstLine = failures[0].GetProperty("message").GetString()!.Split('\n')[0];
if (repeatedText.Code != 1 || !repeatedText.Stdout.Contains(location + firstLine, StringComparison.Ordinal))
    throw new InvalidOperationException("Watch lost the unchanged proof's error: " + repeatedText.Output);
// Simulate a failed state copied with the package. Diagnostic locations use absolute proof paths.
var statePath = Directory.EnumerateFiles(Path.Combine(editor, "selections", twiceKey), "watch.json",
    SearchOption.AllDirectories).Single();
var oldState = System.Text.Json.Nodes.JsonNode.Parse(File.ReadAllText(statePath))!;
oldState["FailureInputs"]!["Root"] = Path.Combine(root, "OldPackage");
File.WriteAllText(statePath, oldState.ToJsonString());
var (relocated, _) = WatchOnce(passes: false);
Expect(relocated, "TwiceProof.lean", "failed", rechecked: true);
var actual = Outcome(relocated, "TwiceProof.lean").GetProperty("report").GetProperty("failures")[0];
if (!JsonElement.DeepEquals(located, actual.GetProperty("source")))
    throw new InvalidOperationException("The failure did not name the current proof location: " + relocated);
// A Lean error without a CIL position stays current when a different method changes in the same assembly.
const string thriceBody = "x + x + x;";
const string changedThriceBody = "x + x + x + 1;";
Edit(third, thriceBody, changedThriceBody);
var (unrelated, _) = WatchOnce(passes: false);
Expect(unrelated, "TwiceProof.lean", "failed", rechecked: false);
Expect(unrelated, "ThriceProof.lean", "failed", rechecked: true);
if (!JsonElement.DeepEquals(failures, Outcome(unrelated, "TwiceProof.lean").GetProperty("cachedFailures")))
    throw new InvalidOperationException("An unrelated edit dropped the Lean error: " + unrelated);
Edit(third, changedThriceBody, thriceBody);
var wideAfter = WideSnapshot();
if (wideAfter.Count != wideBefore.Count || wideAfter.Any(entry =>
        !wideBefore.TryGetValue(entry.Key, out var before) || before != entry.Value))
    throw new InvalidOperationException("Editing the second method touched the first method's files.");
var changedTwice = CodeLength(twiceKey);
WriteTwiceProof(changedTwice);
var (fixedProof, fixTime) = WatchOnce(passes: true);
Expect(fixedProof, "TwiceProof.lean", "verified", rechecked: true);
Expect(fixedProof, "ThriceProof.lean", "verified", rechecked: true);
Expect(fixedProof, "Proof.lean", "verified", rechecked: false);
Console.WriteLine($"PASS a C# edit refreshes and rechecks exactly its method, located at TwiceProof.lean:3 " +
    $"({editedTime.TotalSeconds:F1}s edit to feedback); the other method's files are byte-identical with " +
    $"unchanged times; the fixed proof verifies ({fixTime.TotalSeconds:F1}s)");

// With --goals a cycle reports the goal at each `sorry`, and reports it again while the proof is unchanged, so
// a terminal shows what is left to prove after every save.
File.WriteAllText(twiceProof, $"""
import Extracted.{twiceKey}
namespace TwiceProof
theorem length : Extracted.method0.code.length = {changedTwice} := by
  sorry
#print axioms length
end TwiceProof
open CIL.Safety in
example (frame : Frame) (memory : Memory) :
    ∃ fuel result, run Extracted.program fuel 0 0 [] frame [] memory = .ok result := by
  sorry
""");
JsonElement GoalsCycle(bool build = false)
{
    string[] command = build ? watch : [.. cli, "watch", package, "--format", "json"];
    var result = Execute([.. command, "--once", "--goals"], environment: watchEnvironment);
    var line = result.Stdout.Split('\n').LastOrDefault(text => text.StartsWith('{'))
        ?? throw new InvalidOperationException("watch --goals printed no cycle: " + result.Output);
    return JsonSerializer.Deserialize<JsonElement>(line);
}
var (withoutGoals, _) = WatchOnce(passes: false);
if (Outcome(withoutGoals, "TwiceProof.lean").GetProperty("goals").ValueKind != JsonValueKind.Null)
    throw new InvalidOperationException("watch without --goals reported goals: " + withoutGoals);
JsonElement checkedGoals = default;
JsonElement goalFailures = default;
foreach (var rechecked in new[] { true, false })
{
    var goalsCycle = GoalsCycle();
    // A result recorded without goals does not answer a run that asks for them, so the first cycle rechecks.
    Expect(goalsCycle, "TwiceProof.lean", "failed", rechecked);
    Expect(goalsCycle, "Proof.lean", "verified", rechecked);
    var failed = Outcome(goalsCycle, "TwiceProof.lean");
    if (rechecked)
    {
        checkedGoals = failed.GetProperty("goals");
        goalFailures = failed.GetProperty("report").GetProperty("failures");
    }
    else if (!JsonElement.DeepEquals(checkedGoals, failed.GetProperty("goals")) ||
        !JsonElement.DeepEquals(goalFailures, failed.GetProperty("cachedFailures")))
        throw new InvalidOperationException("Watch changed the diagnostics for a saved goal: " + goalsCycle);
    var open = failed.GetProperty("goals").EnumerateArray().ToArray();
    if (open.Length != 2 || open[1].GetProperty("cil").GetProperty("pc").GetInt32() != 0 ||
        open[0].GetProperty("kind").GetString() != "sorry" ||
        open[0].GetProperty("line").GetInt32() != 4 || open[0].GetProperty("column").GetInt32() != 2 ||
        !open[0].GetProperty("goal").GetString()!.Contains(
            $"⊢ Extracted.method0.code.length = {changedTwice}", StringComparison.Ordinal) ||
        Outcome(goalsCycle, "Proof.lean").GetProperty("goals").GetArrayLength() != 0)
        throw new InvalidOperationException($"watch --goals (rechecked {rechecked}) did not report the hole: " +
            goalsCycle);
}
var goalsText = Execute([.. cli, "watch", package, "--project", project, "--once", "--goals"],
    environment: watchEnvironment).Stdout.ReplaceLineEndings("\n");
if (!goalsText.Contains("  FAILED (unchanged) TwiceProof.lean TwiceProof.length ", StringComparison.Ordinal) ||
    !goalsText.Contains("TwiceProof.lean:4:2: sorry\n", StringComparison.Ordinal) ||
    !goalsText.Contains($"      ⊢ Extracted.method0.code.length = {changedTwice}\n", StringComparison.Ordinal))
    throw new InvalidOperationException("watch --goals did not print the hole's goal: " + goalsText);
var hiddenGoals = WatchOnce(passes: false).Cycle;
Expect(hiddenGoals, "TwiceProof.lean", "failed", rechecked: false);
var hidden = Outcome(hiddenGoals, "TwiceProof.lean");
if (hidden.GetProperty("goals").ValueKind != JsonValueKind.Null ||
    !JsonElement.DeepEquals(goalFailures, hidden.GetProperty("cachedFailures")))
    throw new InvalidOperationException("Omitting --goals lost the cached failure or printed a goal: " + hidden);

void ExpectCurrentPosition(JsonElement cycle)
{
    Expect(cycle, "TwiceProof.lean", "failed", rechecked: true);
    Expect(cycle, "Proof.lean", "verified", rechecked: false);
    var fresh = Outcome(cycle, "TwiceProof.lean").GetProperty("report");
    if (fresh.GetProperty("method").GetProperty("assemblySha256").GetString() != Sha(assembly) ||
        fresh.GetProperty("failures").GetArrayLength() == 0)
        throw new InvalidOperationException("Expected fresh diagnostics for the current assembly: " + cycle);
}
// The goal's CIL position binds diagnostics to the DLL and PDB produced by this cycle's build.
Edit(third, thriceBody, changedThriceBody);
var changedThird = GoalsCycle(build: true);
ExpectCurrentPosition(changedThird);
Expect(changedThird, "ThriceProof.lean", "failed", rechecked: true);
Edit(third, changedThriceBody, thriceBody);
var restoredThird = GoalsCycle(build: true);
ExpectCurrentPosition(restoredThird);
Expect(restoredThird, "ThriceProof.lean", "verified", rechecked: true);

// Padding changes one input digest without changing the generated code or visible sequence points.
var images = new[] { pdb, assembly }.ToDictionary(path => path, File.ReadAllBytes);
try
{
    foreach (var (path, bytes) in images)
    {
        File.WriteAllBytes(path, [.. bytes, 0]);
        var changedInput = GoalsCycle();
        ExpectCurrentPosition(changedInput);
        Expect(changedInput, "ThriceProof.lean", "verified", rechecked: false);
        if (Refreshed(changedInput).Length != 0)
            throw new InvalidOperationException($"Padding {path} rebuilt editor sources: {changedInput}");
    }
}
finally
{
    foreach (var (path, bytes) in images) File.WriteAllBytes(path, bytes);
}
WriteTwiceProof(changedTwice);
var (filled, _) = WatchOnce(passes: true);
Expect(filled, "TwiceProof.lean", "verified", rechecked: true);
Console.WriteLine("PASS watch --goals reports the goal at a proof's `sorry` each cycle, changed or not");

// A helper whose module name needs quotes is a source of the proof that imports it, so changing it rechecks the proof.
var quotedHelper = Path.Combine(package, "Client", "My Lemmas.lean");
const string HelperHolds = "theorem helper : 1 + 1 = 2 := rfl\n";
File.WriteAllText(quotedHelper, HelperHolds);
Edit(thriceProof, $"import Extracted.{thriceKey}\n", $"import Extracted.{thriceKey}\nimport Client.«My Lemmas»\n");
var (quotedImport, _) = WatchOnce(passes: true);
Expect(quotedImport, "ThriceProof.lean", "verified", rechecked: true);
Edit(quotedHelper, "1 + 1 = 2", "1 + 1 = 3");
var (brokenHelper, _) = WatchOnce(passes: false);
Expect(brokenHelper, "ThriceProof.lean", "failed", rechecked: true);
Expect(brokenHelper, "TwiceProof.lean", "verified", rechecked: false);
File.WriteAllText(quotedHelper, HelperHolds);
var (restoredHelper, _) = WatchOnce(passes: true);
Expect(restoredHelper, "ThriceProof.lean", "verified", rechecked: true);
Console.WriteLine("PASS watch rechecks a proof after a change to a helper with a quoted module name");

// MSBuild saves this edit after compilation, while the old output still verifies every proof.
const string savedTwiceBody = "x + x + 2;";
File.WriteAllText(Path.Combine(consumer, "watch-save.txt"),
    File.ReadAllText(arith).Replace(changedTwiceBody, savedTwiceBody, StringComparison.Ordinal));
var (superseded, _) = WatchOnce(passes: false);
ExpectSuperseded(superseded);
if (Directory.EnumerateFiles(Path.Combine(editor, "selections"), "verified.json",
        SearchOption.AllDirectories).Any())
    throw new InvalidOperationException("A source save during the build left an earlier certificate.");
var (settled, _) = WatchOnce(passes: true);
Expect(settled, "TwiceProof.lean", "verified", rechecked: true);
if (!Refreshed(settled).Contains("Extracted." + twiceKey))
    throw new InvalidOperationException("The next build missed the saved method: " + settled);
Console.WriteLine("PASS watch --once rejects a save during the build and verifies the next build");

// All three methods have symbols. Check the modules before Lake can rebuild an import.
string[] watchedKeys = [key, twiceKey, thriceKey];
var selectionHashes = watchedKeys.Select(id => Path.Combine(editor, "selections", id, "selection.json"))
    .ToDictionary(path => path, path => Sha(path));
var watchedModules = watchedKeys.SelectMany(id => new[] { "Extracted", "ExtractedSymbols" }
    .Select(name => (Key: id, Name: name + "." + id, Source: Path.Combine(editor, name, id + ".lean"),
        Compiled: Path.Combine(compiledModules, name, id + ".olean"),
        Ir: Path.Combine(editorBuild, "ir", name, id + ".c")))).ToArray();
void ExpectEditorModules(string[] missing, string? heldOutput = null)
{
    foreach (var (path, hash) in selectionHashes)
        if (!File.Exists(path) || Sha(path) != hash)
            throw new InvalidOperationException("Watch lost or changed a selection: " + path);
    foreach (var module in watchedModules)
    {
        var present = !missing.Contains(module.Key, StringComparer.Ordinal);
        var index = Path.ChangeExtension(module.Compiled, ".ilean");
        foreach (var path in new[] { module.Source, module.Compiled, index, module.Compiled + ".hash", module.Ir })
            if (path != heldOutput && File.Exists(path) != present)
                throw new InvalidOperationException((present ? "Missing editor file: " : "Stale editor file: ") + path);
    }
    // Include Lake's traces, hashes, .ilean files and IR, even when the .olean has gone.
    if (!Directory.Exists(editorBuild)) return;
    foreach (var id in missing)
        foreach (var path in Directory.EnumerateFiles(editorBuild, id + ".*", SearchOption.AllDirectories))
            if (path != heldOutput &&
                Path.GetFileName(Path.GetDirectoryName(path)) is "Extracted" or "ExtractedSymbols")
                throw new InvalidOperationException("Stale Lake output: " + path);
}

void ExpectBuildFailure(JsonElement cycle, string? heldOutput = null, string? source = null,
    bool boxing = false)
{
    // Roslyn localizes the text of CS1002. The missing token is always the semicolon.
    var (line, column, code, detail) = boxing ? (6, 42, "LCIL0001", "'box'") : (5, 48, "CS1002", ";");
    var errors = cycle.GetProperty("build").EnumerateArray().ToArray();
    if (cycle.GetProperty("passed").GetBoolean() || errors.Length != 1 ||
        errors[0].GetProperty("file").GetString() != Path.GetFullPath(source ?? arith) ||
        errors[0].GetProperty("line").GetInt32() != line || errors[0].GetProperty("column").GetInt32() != column ||
        errors[0].GetProperty("code").GetString() != code ||
        !errors[0].GetProperty("message").GetString()!.Contains(detail, StringComparison.Ordinal))
        throw new InvalidOperationException("The build failure is not located in the C# source: " + cycle);
    Expect(cycle, "Proof.lean", "stale", rechecked: true);
    Expect(cycle, "TwiceProof.lean", "stale", rechecked: true);
    Expect(cycle, "ThriceProof.lean", "stale", rechecked: true);
    if (Refreshed(cycle).Length != 0)
        throw new InvalidOperationException("A failed build reported refreshed modules: " + cycle);
    var selections = Path.Combine(editor, "selections");
    if (Directory.EnumerateFiles(selections, "verified.json", SearchOption.AllDirectories).Any() ||
        Directory.EnumerateFiles(selections, "watch.json", SearchOption.AllDirectories).Any())
        throw new InvalidOperationException("A failed build left an earlier certificate or saved result.");
    ExpectEditorModules(watchedKeys, heldOutput);
}

void ExpectBuildRecovery(JsonElement cycle)
{
    Expect(cycle, "Proof.lean", "verified", rechecked: true);
    Expect(cycle, "TwiceProof.lean", "verified", rechecked: true);
    Expect(cycle, "ThriceProof.lean", "verified", rechecked: true);
    ExpectEditorModules([]);
    if (!Refreshed(cycle).ToHashSet(StringComparer.Ordinal).SetEquals(watchedModules.Select(module => module.Name)))
        throw new InvalidOperationException("Recovery did not refresh all watched modules: " + cycle);
}

const string brokenBody = "x + x";
ExpectEditorModules([]);
var codeImport = watchedModules.Single(module => module.Name == "Extracted." + twiceKey);
var symbolIndex = watchedModules.Single(module => module.Name == "ExtractedSymbols." + thriceKey);
string[] missingOutputs = [codeImport.Name, symbolIndex.Name];
var retained = watchedModules.Select(module => module.Source)
    .Concat([proof, twiceProof, thriceProof])
    .Concat(watchedModules.Where(module => !missingOutputs.Contains(module.Name))
        .SelectMany(module => new[] { module.Compiled, Path.ChangeExtension(module.Compiled, ".ilean") }))
    .Concat(Directory.EnumerateFiles(editor, "verified.json", SearchOption.AllDirectories))
    .ToDictionary(path => path, path => (Sha(path), File.GetLastWriteTimeUtc(path)));
File.Delete(codeImport.Compiled);
// A directory in place of the output blocks Lake even on runners allowed to write read-only files.
File.Delete(Path.ChangeExtension(codeImport.Compiled, ".ilean"));
Directory.CreateDirectory(codeImport.Compiled);
try
{
    var blocked = Execute([.. cli, "watch", package, "--once"], environment: watchEnvironment);
    if (blocked.Code == 0 || !blocked.Output.Contains(twiceKey, StringComparison.Ordinal))
        throw new InvalidOperationException("Watch did not report the blocked editor import: " + blocked.Output);
}
finally { Directory.Delete(codeImport.Compiled); }
File.Delete(Path.ChangeExtension(symbolIndex.Compiled, ".ilean"));
var (recoveredOutputs, _) = WatchOnce(passes: true);
ExpectEditorModules([]);
Expect(recoveredOutputs, "Proof.lean", "verified", rechecked: false);
Expect(recoveredOutputs, "TwiceProof.lean", "verified", rechecked: false);
Expect(recoveredOutputs, "ThriceProof.lean", "verified", rechecked: false);
var rebuilt = Refreshed(recoveredOutputs).Order(StringComparer.Ordinal);
if (!rebuilt.SequenceEqual(missingOutputs.Order(StringComparer.Ordinal)) ||
    retained.Any(pair => pair.Value != (Sha(pair.Key), File.GetLastWriteTimeUtc(pair.Key))))
    throw new InvalidOperationException("Repair changed other modules, sources or certificates: " + recoveredOutputs);
Console.WriteLine("PASS watch repairs missing editor imports and indexes without rechecking proofs");
Edit(arith, savedTwiceBody, brokenBody);
if (OperatingSystem.IsWindows())
{
    // The editor's open file must not prevent invalidation of any other output.
    var heldOutput = Path.Combine(compiledModules, "Extracted", twiceKey + ".olean");
    using var held = File.Open(heldOutput, FileMode.Open, FileAccess.Read, FileShare.Read);
    ExpectBuildFailure(WatchOnce(passes: false, lockedFile: heldOutput).Cycle, heldOutput);
}
var (broken, _) = WatchOnce(passes: false);
ExpectBuildFailure(broken);
var staleEditor = CheckProof(twiceProof);
if (staleEditor.Code == 0 || !staleEditor.Output.Contains(twiceKey, StringComparison.Ordinal))
    throw new InvalidOperationException("Expected a missing editor import after build failure: " + staleEditor.Output);
Edit(arith, brokenBody, changedTwiceBody);
var (restored, _) = WatchOnce(passes: true);
ExpectBuildRecovery(restored);
Console.WriteLine("PASS a failed C# build at Arith.cs:5 invalidates certificates and editor imports while " +
    "keeping all three selections for recovery");

// A proof whose method is renamed away reports it, and its editor module is removed so the editor fails too.
Edit(arith, "Twice(ulong x)", "Doubled(ulong x)");
var (renamed, _) = WatchOnce(passes: false);
Expect(renamed, "TwiceProof.lean", "missing", rechecked: true);
Expect(renamed, "Proof.lean", "verified", rechecked: false);
ExpectEditorModules([twiceKey]);
if (!Outcome(renamed, "TwiceProof.lean").GetProperty("message").GetString()!.Contains("no longer in the assembly",
        StringComparison.Ordinal) ||
    File.Exists(Path.Combine(editor, "Extracted", twiceKey + ".lean")) || CheckProof(twiceProof).Code == 0)
    throw new InvalidOperationException("A renamed method was not reported missing: " + renamed);
Console.WriteLine("PASS a renamed method is reported missing and its proof fails at its import in the editor");
var renamedAssembly = Path.Combine(watchTemp, "renamed.dll");
File.Copy(assembly, renamedAssembly);
File.Copy(pdb, Path.ChangeExtension(renamedAssembly, ".pdb"));

// The loop: a running watch notices the C# edit, rebuilds and reports without any command.
var loop = new ProcessStartInfo(watch[0]) { RedirectStandardOutput = true, RedirectStandardError = true };
foreach (var (name, value) in watchEnvironment) loop.Environment[name] = value;
foreach (var argument in watch.Skip(1)) loop.ArgumentList.Add(argument);
using var watcher = Process.Start(loop)!;
var cycles = new BlockingCollection<string>();
watcher.OutputDataReceived += (_, line) => { if (line.Data?.StartsWith('{') == true) cycles.Add(line.Data); };
watcher.ErrorDataReceived += (_, _) => { };
watcher.BeginOutputReadLine();
watcher.BeginErrorReadLine();
try
{
    JsonElement Next()
    {
        if (!cycles.TryTake(out var line, TimeSpan.FromMinutes(10)))
            throw new InvalidOperationException("watch reported no cycle within ten minutes.");
        return JsonSerializer.Deserialize<JsonElement>(line);
    }
    Next();
    var edit = Stopwatch.StartNew();
    Edit(arith, "Doubled(ulong x)", "Twice(ulong x)");
    var noticed = Next();
    var feedback = edit.Elapsed;
    Expect(noticed, "TwiceProof.lean", "verified", rechecked: true);
    Expect(noticed, "Proof.lean", "verified", rechecked: false);
    ExpectEditorModules([]);
    Console.WriteLine($"PASS a running watch rebuilds, refreshes and verifies the restored method " +
        $"{feedback.TotalSeconds:F1}s after the C# edit");

    int BuildCount() => File.ReadLines(Path.Combine(consumer, "watch-builds.txt")).Count();
    void ExpectConfigBuild(string path, Action change)
    {
        var before = BuildCount();
        change();
        var cycle = Next();
        if (!cycle.GetProperty("passed").GetBoolean() || BuildCount() != before + 1)
            throw new InvalidOperationException($"Expected one successful rebuild after changing {path}: {cycle}");
    }

    // Publish complete input files between polls, including when replacing an existing setting.
    static void InstallConfig(string path, string content)
    {
        var staged = path + ".tmp";
        File.WriteAllText(staged, content);
        File.Move(staged, path, overwrite: true);
    }

    void AddConfig(string path, string content) =>
        ExpectConfigBuild(path, () => InstallConfig(path, content));

    // Preserve the fixture's output path by importing the original props from their own directories.
    foreach (var name in new[] { "Directory.Build.props", "Directory.Packages.props" })
    {
        var import = Path.GetRelativePath(root, At(name));
        AddConfig(Path.Combine(root, name), $"<Project><Import Project=\"{import}\" /></Project>");
    }
    AddConfig(project + ".user", "<Project />");
    AddConfig(Path.Combine(root, "Directory.Build.rsp"), "-p:WatchMarker=true");
    AddConfig(Path.Combine(root, "NuGet.Config"), "<configuration />");
    AddConfig(Path.Combine(root, ".editorconfig"), "# Parent settings");
    var nested = Directory.CreateDirectory(Path.Combine(consumer, "Nested")).FullName;
    AddConfig(Path.Combine(nested, ".editorconfig"), "# Project settings");
    AddConfig(Path.Combine(root, ".globalconfig"), "# Parent analyzer settings");
    AddConfig(Path.Combine(nested, ".globalconfig"), "# Project analyzer settings");
    AddConfig(Path.Combine(nested, "Math.CS"), "// Mixed-case source");
    foreach (var file in new[] { "Library.CsProj", "Shared.PROPS", "Build.Targets" })
        AddConfig(Path.Combine(nested, file), "<Project />");

    Run(["dotnet", "build", At("SourceDiagnostics"), "-c", "Release"]);
    var methods = Path.Combine(consumer, "LeanCIL.methods.txt");
    AddConfig(methods, "M:Workspace.Arith.Twice(System.UInt64)");
    InstallConfig(methods, "M:Workspace.Arith.Box(System.UInt64)");
    ExpectBuildFailure(Next(), boxing: true);
    InstallConfig(methods, "M:Workspace.Arith.Twice(System.UInt64)");
    ExpectBuildRecovery(Next());
    ExpectConfigBuild(methods, () => File.Delete(methods));
    Console.WriteLine("PASS watch rebuilds for mixed-case inputs and reports and clears selected analyzer errors");

    using var config = JsonDocument.Parse(File.ReadAllText(At("global.json")));
    var sdk = config.RootElement.GetProperty("sdk");
    var pin = JsonSerializer.Serialize(new { sdk = new
    {
        version = sdk.GetProperty("version").GetString(), rollForward = sdk.GetProperty("rollForward").GetString()
    } });
    var parentPin = Path.Combine(root, "global.json");
    var projectPin = Path.Combine(consumer, "global.json");
    AddConfig(parentPin, pin + " ");
    AddConfig(projectPin, pin + " ");
    ExpectConfigBuild(projectPin, () => File.Delete(projectPin));

    // Replace the SDK pin without changing its length or timestamp. Use another spelling where it resolves.
    var alias = Path.Combine(root, "GLOBAL.JSON");
    var replacementPin = Path.Combine(root, "replacement.json");
    File.WriteAllText(replacementPin, pin + "\t");
    File.SetLastWriteTimeUtc(replacementPin, File.GetLastWriteTimeUtc(parentPin));
    ExpectConfigBuild(parentPin, () => File.Move(replacementPin, File.Exists(alias) ? alias : parentPin, true));
    Console.WriteLine("PASS watch rebuilds for inherited build settings and added, removed or replaced SDK pins");

    // Only the inherited targets change. The alternate source lies outside both watched directories.
    var alternateSource = Path.Combine(root, "Source (alternate)", "Arith.cs");
    Directory.CreateDirectory(Path.GetDirectoryName(alternateSource)!);
    File.Copy(arith, alternateSource);
    Edit(alternateSource, changedTwiceBody, twiceBody);
    var targets = Path.Combine(root, "Directory.Build.targets");
    // The compiler can print both ends of a span. Watch links to its start.
    const string useAlternate = """
        <Project>
          <PropertyGroup><ErrorEndLocation>true</ErrorEndLocation></PropertyGroup>
          <ItemGroup>
            <Compile Remove="Arith.cs" />
            <Compile Include="$(MSBuildThisFileDirectory)Source (alternate)/Arith.cs" />
          </ItemGroup>
        </Project>
        """;
    var beforeSwitch = BuildCount();
    InstallConfig(targets, useAlternate);
    Expect(Next(), "TwiceProof.lean", "failed", rechecked: true);
    File.Delete(targets);
    Expect(Next(), "TwiceProof.lean", "verified", rechecked: true);
    if (BuildCount() != beforeSwitch + 2)
        throw new InvalidOperationException("Switching sources through inherited targets must rebuild each time.");
    Console.WriteLine("PASS changing only inherited targets changes the checked method and proof verdict");

    Edit(alternateSource, twiceBody, brokenBody);
    InstallConfig(targets, useAlternate);
    ExpectBuildFailure(Next(), source: alternateSource);
    File.Delete(targets);
    ExpectBuildRecovery(Next());
    Console.WriteLine("PASS a failed inherited build invalidates results until the targets file is removed");

    // A source failure also stays stale on a proof save until the project builds again.
    Edit(arith, changedTwiceBody, brokenBody);
    ExpectBuildFailure(Next());
    var failedBuilds = BuildCount();
    File.AppendAllText(twiceProof, "\n-- Proof edit while the project is broken.\n");
    ExpectBuildFailure(Next());
    var retriedBuilds = BuildCount();
    if (retriedBuilds != failedBuilds + 1)
        throw new InvalidOperationException("A proof save must retry the failed build once.");

    Edit(arith, brokenBody, changedTwiceBody);
    var recovered = Next();
    ExpectBuildRecovery(recovered);
    var recoveredBuilds = BuildCount();
    if (recoveredBuilds != retriedBuilds + 1)
        throw new InvalidOperationException("Verification resumed without a successful rebuild.");

    // An identical SDK pin and a differently cased sibling on case-sensitive volumes leave the build current.
    File.Copy(parentPin, replacementPin);
    File.SetLastWriteTimeUtc(replacementPin, File.GetLastWriteTimeUtc(parentPin).AddMinutes(-1));
    File.Move(replacementPin, parentPin, true);
    if (!File.Exists(alias)) InstallConfig(alias, pin);
    Edit(twiceProof, " := by decide", " + 1 := by decide");
    Expect(Next(), "TwiceProof.lean", "failed", rechecked: true);
    if (BuildCount() != recoveredBuilds)
        throw new InvalidOperationException("Replacing a pin with identical contents rebuilt the project.");
    WriteTwiceProof(changedTwice);
    Expect(Next(), "TwiceProof.lean", "verified", rechecked: true);
    if (BuildCount() != recoveredBuilds)
        throw new InvalidOperationException("Editing or repairing a proof rebuilt a successful C# project.");
    Console.WriteLine("PASS watch retries broken builds on proof saves and skips builds after recovery");

    // Replace the build exactly once during verification, after watch has extracted every method.
    void ReplaceDuringVerification(string replacement) => File.WriteAllText(twiceProof, $$"""
        import Extracted.{{twiceKey}}
        run_cmd do
          let original : System.FilePath := {{LeanString(replacement)}}
          if ← original.pathExists then
            let symbols ← IO.FS.readBinFile {{LeanString(Path.ChangeExtension(replacement, ".pdb"))}}
            IO.FS.writeBinFile {{LeanString(pdb)}} symbols
            IO.FS.writeBinFile {{LeanString(assembly)}} (← IO.FS.readBinFile original)
            IO.FS.removeFile original
        theorem TwiceProof.length : Extracted.method0.code.length > 0 := by decide
        #print axioms TwiceProof.length
        """);
    ReplaceDuringVerification(originalAssembly);
    ExpectSuperseded(Next());
    var replaced = Next();
    Expect(replaced, "TwiceProof.lean", "verified", rechecked: true);
    if (!replaced.GetProperty("passed").GetBoolean() || !Refreshed(replaced).Contains("Extracted." + twiceKey) ||
        Sha(twiceModule) != originalTwice || BuildCount() != recoveredBuilds)
        throw new InvalidOperationException("Watch lost the assembly replacement during verification: " + replaced);
    Console.WriteLine("PASS watch notices an assembly replaced during verification without another project build");
    ReplaceDuringVerification(renamedAssembly);
    ExpectSuperseded(Next());
    var missingCycle = Next();
    Expect(missingCycle, "TwiceProof.lean", "missing", rechecked: true);
    if (File.Exists(twiceModule) || BuildCount() != recoveredBuilds ||
        Directory.EnumerateFiles(Path.Combine(editor, "selections", twiceKey), "verified.json",
            SearchOption.AllDirectories).Any())
        throw new InvalidOperationException("Watch retained the renamed method or rebuilt the project: " +
            missingCycle);
    Console.WriteLine("PASS watch drops the certificate and editor module of a method renamed during verification");
}
finally
{
    if (!watcher.HasExited) watcher.Kill(entireProcessTree: true);
    watcher.WaitForExit();
}

// Two proofs share one selection. Each keeps its own ordinary verification inputs and certificate.
void CheckWatchReuse()
{
    foreach (var selection in new[] { key, twiceKey })
        Run([.. cli, "workspace", "--remove", selection, "--proof-root", package]);
    var replacement = File.ReadAllBytes(assembly);
    Run(["dotnet", "build", project, "-c", "Release", "--no-incremental"]);
    var checkedAssembly = Sha(assembly);
    var profile = Path.Combine(watchTemp, "scalar.json");
    var scalar = ExtractionIdentity.Read(output).Root.GetProperty("profile").EnumerateObject()
        .ToDictionary(item => JsonNamingPolicy.CamelCase.ConvertName(item.Name), item => item.Value);
    File.WriteAllText(profile, JsonSerializer.Serialize(scalar));
    const string otherFile = "OtherThrice.lean";
    const string otherTheorem = "OtherThrice.nonempty";
    const string firstTheorem = "ThriceProof.length";
    var otherProof = Path.Combine(package, otherFile);
    File.AppendAllText(thriceProof, "\n-- Recheck both proofs on the first cycle.\n");
    File.WriteAllText(otherProof, $"""
        import Extracted.{thriceKey}
        theorem {otherTheorem} : Extracted.method0.code.length = 999 := by decide
        #print axioms {otherTheorem}
        """);
    var shared = KeyOf(Run([.. cli, "workspace", assembly, "Workspace.Third::Thrice(ulong)", "--profile",
        "@" + profile, "--proof", otherProof, "--theorem", otherTheorem]));
    if (shared != thriceKey) throw new InvalidOperationException("The second proof selected a different extraction.");
    var module = Path.Combine(editor, "Extracted", shared + ".lean");
    var names = Path.Combine(editor, "ExtractedSymbols", shared + ".lean");
    var extracted = Sha(module);
    var editorSymbols = Sha(names);

    var bundled = Path.Combine("verification", "CIL", "ProfileEquivalence.lean");
    File.Copy(Path.Combine(toolSource, bundled), Path.Combine(toolCopy, bundled), overwrite: true);
    var tool = Path.Combine(toolCopy, Path.GetFileName(ExtractorPath));
    var start = new ProcessStartInfo(cli[0]) { RedirectStandardOutput = true, RedirectStandardError = true };
    foreach (var (name, value) in watchEnvironment) start.Environment[name] = value;
    foreach (var argument in new[] { tool, "watch", package, "--format", "json" })
        start.ArgumentList.Add(argument);
    using var reports = new BlockingCollection<string>();
    using var progress = new BlockingCollection<string>();
    using var live = Process.Start(start)!;
    live.OutputDataReceived += (_, line) =>
    {
        if (line.Data is null) reports.CompleteAdding();
        else if (line.Data.StartsWith('{')) reports.Add(line.Data);
    };
    live.ErrorDataReceived += (_, line) =>
    {
        if (line.Data is null) progress.CompleteAdding();
        else if (line.Data.StartsWith("Watch cycle ", StringComparison.Ordinal) ||
            line.Data.Contains("Restart leancil watch", StringComparison.Ordinal)) progress.Add(line.Data);
    };
    live.BeginOutputReadLine();
    live.BeginErrorReadLine();
    var number = 0;
    JsonElement Next(int prepared, bool passes = true)
    {
        if (!reports.TryTake(out var line, TimeSpan.FromMinutes(10)))
            throw new InvalidOperationException("No watch cycle for the shared extraction.");
        var cycle = JsonSerializer.Deserialize<JsonElement>(line);
        var expected = $"Watch cycle {++number}: prepared {prepared}, reused {1 - prepared}";
        if (!progress.TryTake(out var actual, TimeSpan.FromSeconds(30)) || actual != expected)
            throw new InvalidOperationException($"Expected '{expected}', got '{actual}' for {cycle}");
        if (cycle.GetProperty("cycle").GetInt32() != number || cycle.GetProperty("results").GetArrayLength() != 2 ||
            cycle.GetProperty("passed").GetBoolean() != passes)
            throw new InvalidOperationException("Unexpected shared selection result: " + cycle);
        return cycle;
    }
    try
    {
        var initial = Next(prepared: 1, passes: false);
        Expect(initial, otherFile, "failed", rechecked: true);
        Expect(initial, "ThriceProof.lean", "verified", rechecked: true);
        var copies = Directory.GetDirectories(Path.Combine(editor, "selections", shared, "proofs"))
            .ToDictionary(directory => JsonSerializer.Deserialize<JsonElement>(
                File.ReadAllText(Path.Combine(directory, "verification.json"))).GetProperty("theorem").GetString()!);
        var symbols = Sha(Path.Combine(copies[firstTheorem], "Symbols.lean"));
        var certificate = Path.Combine(copies[firstTheorem], "verified.json");
        var checkedAt = File.GetLastWriteTimeUtc(certificate);
        void CheckCopy(string theorem, bool withSymbols, bool verified = true)
        {
            var directory = copies[theorem];
            var identity = ExtractionIdentity.Read(directory);
            var path = identity.Root.GetProperty("assemblyPath").GetString()!;
            var source = Path.Combine(directory, "Symbols.lean");
            if (ExtractionIdentity.Resolve(directory, path) != Path.GetFullPath(assembly) ||
                identity.Root.GetProperty("assemblySha256").GetString() != checkedAssembly ||
                identity.GeneratedSha256 != extracted || Sha(Path.Combine(directory, "Extracted.lean")) != extracted ||
                File.Exists(source) != withSymbols || (withSymbols && Sha(source) != symbols))
                throw new InvalidOperationException("Incorrect extraction for " + theorem);
            var result = Path.Combine(directory, "verified.json");
            if (File.Exists(result) != verified)
                throw new InvalidOperationException("Unexpected certificate state for " + theorem);
            if (!verified) return;
            var record = JsonSerializer.Deserialize<JsonElement>(File.ReadAllText(result));
            if (record.GetProperty("theorem").GetString() != theorem ||
                record.GetProperty("assemblySha256").GetString() != checkedAssembly ||
                record.GetProperty("identitySha256").GetString() != identity.Sha256)
                throw new InvalidOperationException("Incorrect certificate for " + theorem);
        }
        CheckCopy(otherTheorem, withSymbols: true, verified: false);
        CheckCopy(firstTheorem, withSymbols: true);

        // Generated files are outputs. Only the proof save wakes watch, which must repair all three.
        File.WriteAllText(module, "axiom forged : False\n");
        File.WriteAllText(names, "-- stale editor symbols\n");
        File.WriteAllText(Path.Combine(copies[otherTheorem], "Symbols.lean"), "-- stale proof symbols\n");
        File.WriteAllText(Path.Combine(copies[otherTheorem], "verification.json"), "{");
        Edit(otherProof, " = 999 :=", " > 0 :=");
        var repaired = Next(prepared: 0);
        Expect(repaired, otherFile, "verified", rechecked: true);
        Expect(repaired, "ThriceProof.lean", "verified", rechecked: false);
        if (!Refreshed(repaired).Contains("Extracted." + shared) || Sha(module) != extracted ||
            Sha(names) != editorSymbols)
            throw new InvalidOperationException("Watch did not restore the editor modules: " + repaired);
        CheckCopy(otherTheorem, withSymbols: true);

        File.AppendAllText(otherProof, "\n-- A second proof-only edit.\n");
        var saved = Next(prepared: 0);
        Expect(saved, otherFile, "verified", rechecked: true);
        Expect(saved, "ThriceProof.lean", "verified", rechecked: false);
        if (Refreshed(saved).Length != 0 || File.GetLastWriteTimeUtc(certificate) != checkedAt)
            throw new InvalidOperationException("The proof saves rewrote the unchanged proof or modules: " + saved);
        Console.WriteLine("PASS watch reuses one extraction across proofs and repairs forged modules on proof saves");

        File.AppendAllText(profile, "\n");
        var equivalent = Next(prepared: 1);
        Expect(equivalent, otherFile, "verified", rechecked: false);
        Expect(equivalent, "ThriceProof.lean", "verified", rechecked: false);
        if (Refreshed(equivalent).Length != 0)
            throw new InvalidOperationException("An equivalent execution profile changed the modules: " + equivalent);
        foreach (var directory in copies.Values)
            File.WriteAllText(Path.Combine(directory, "verification.json"), "{");
        File.Delete(pdb);
        var noSymbols = Next(prepared: 1);
        Expect(noSymbols, otherFile, "verified", rechecked: true);
        Expect(noSymbols, "ThriceProof.lean", "verified", rechecked: true);
        if (File.Exists(names) || !Refreshed(noSymbols).Contains("Extracted." + shared))
            throw new InvalidOperationException("Watch kept stale symbols after PDB removal: " + noSymbols);
        ExpectOnlyCode(editorBuild, shared);
        CheckCopy(firstTheorem, withSymbols: false);
        CheckCopy(otherTheorem, withSymbols: false);

        // Select the built-in profile before replacing only an unrelated method, with no PDB.
        var selectionPath = Path.Combine(editor, "selections", shared, "selection.json");
        var record = System.Text.Json.Nodes.JsonNode.Parse(File.ReadAllText(selectionPath))!;
        record["Profile"] = "scalar";
        File.WriteAllText(selectionPath + ".tmp", record.ToJsonString());
        File.Move(selectionPath + ".tmp", selectionPath, overwrite: true);
        var builtIn = Next(prepared: 1);
        Expect(builtIn, otherFile, "verified", rechecked: false);
        Expect(builtIn, "ThriceProof.lean", "verified", rechecked: false);
        var retained = Sha(certificate);
        File.WriteAllBytes(assembly, replacement);
        if (Sha(assembly) == checkedAssembly) throw new InvalidOperationException("Expected a different assembly.");
        var unchanged = Next(prepared: 0);
        Expect(unchanged, otherFile, "verified", rechecked: false);
        Expect(unchanged, "ThriceProof.lean", "verified", rechecked: false);
        if (Refreshed(unchanged).Length != 0)
            throw new InvalidOperationException("An unrelated method rename refreshed Thrice: " + unchanged);
        CheckCopy(firstTheorem, withSymbols: false);
        CheckCopy(otherTheorem, withSymbols: false);
        File.AppendAllText(otherProof, "\n-- Verify against the replacement assembly.\n");
        var refreshed = Next(prepared: 1);
        Expect(refreshed, otherFile, "verified", rechecked: true);
        Expect(refreshed, "ThriceProof.lean", "verified", rechecked: false);
        checkedAssembly = Sha(assembly);
        CheckCopy(otherTheorem, withSymbols: false);
        if (Sha(certificate) != retained)
            throw new InvalidOperationException("A new proof relabelled its sibling's certificate.");
        Console.WriteLine("PASS watch skips unrelated arithmetic changes and binds a new proof to the current DLL");

        File.Move(tool, tool + ".loaded");
        File.WriteAllText(tool, "replacement tool");
        if (!live.WaitForExit(TimeSpan.FromSeconds(30)))
            throw new InvalidOperationException("Watch kept running after its executable changed.");
        live.WaitForExit();
        if (live.ExitCode == 0 ||
            !progress.Any(line => line.Contains("Restart leancil watch", StringComparison.Ordinal)) ||
            copies.Values.Any(directory => File.Exists(Path.Combine(directory, "verified.json")) ||
                File.Exists(Path.Combine(directory, "watch.json"))))
            throw new InvalidOperationException("Watch did not invalidate both proofs after a tool replacement.");
        Console.WriteLine("PASS replacing the running tool clears both proofs and requires a restart");
    }
    finally
    {
        if (!live.HasExited) live.Kill(entireProcessTree: true);
        live.WaitForExit();
    }
}
CheckWatchReuse();

// An edit that moves later bodies leaves their generated evidence unchanged, which the refreshes above rely on.
Run(["dotnet", "run", "--file", At("Tests/IncrementalEvidence.cs")], streamOutput: true,
    progress: "Incremental evidence of unedited methods");

partial class Program
{
    [GeneratedRegex(@"import Extracted\.([A-Za-z0-9_]+)")]
    private static partial Regex WorkspaceImport { get; }

    [GeneratedRegex(@"^(\d+)\s*$", RegexOptions.Multiline)]
    private static partial Regex InstructionCount { get; }

    [GeneratedRegex("^srcDir = \"([^\"]+)\"$", RegexOptions.Multiline)]
    private static partial Regex WorkspaceSource { get; }
}
