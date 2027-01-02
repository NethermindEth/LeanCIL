#!/usr/bin/env dotnet
#:property PublishAot=false
#:include Verification/FixtureFailures.cs
#:include CI/VerificationSteps.cs

using System.Diagnostics;
using System.Reflection;
using System.Security.Cryptography;
using System.Text.Json;

if (args is ["--child", var path])
{
    Console.WriteLine("stdout " + path);
    Console.Error.WriteLine("stderr " + path);
    Environment.ExitCode = 19;
    return;
}

var root = Directory.CreateTempSubdirectory("LeanCIL jobs & ").FullName;
var output = Path.Combine(root, "step output");
var digest = new string('a', 64);
var checks = 0;
void Require(bool condition, string message)
{
    if (!condition) throw new InvalidOperationException(message);
    checks++;
}

void Reject(Action test, string message)
{
    try { test(); }
    catch (InvalidDataException) { checks++; return; }
    throw new InvalidOperationException(message);
}

void Preparation(string name, bool donated, bool reviewed, int reuse, int incremental, int fresh)
{
    var library = Path.Combine(root, name);
    if (donated) Directory.CreateDirectory(library);
    File.WriteAllText(output, "");
    var calls = new List<string>();
    int Run(string[] command)
    {
        if (command is not ["run", "--file", "scripts/PrepareLibrary.cs", "--", var path, ..] || path != library)
            throw new InvalidDataException("Unexpected preparation command");
        calls.Add(command.Length == 5 ? "fresh" : command[5]);
        if (command.Length == 5)
        {
            Require(!Directory.Exists(library), "Fresh build inherited partial output");
            return fresh;
        }
        if (command[5] == "--reuse")
        {
            Require(command[6] == digest && (reviewed ? command is [.., "--producer-replayed"] : command.Length == 7),
                "Wrong reuse arguments");
            return reuse;
        }
        Require(command is [.., "--incremental", var donor, var sha] && donor == library + "-donor" &&
            Directory.Exists(donor) && !Directory.Exists(library) && sha == digest, "Wrong incremental donor");
        Directory.CreateDirectory(library);
        return incremental;
    }
    var code = VerificationSteps.Prepare(library, donated ? digest : "", reviewed, output, Run);
    var expected = !donated ? "fresh" : reuse == 0 ? "--reuse" :
        incremental == 0 ? "--reuse --incremental" : "--reuse --incremental fresh";
    Require(string.Join(' ', calls) == expected, name + " preparation order");
    Require(code == (expected.EndsWith("fresh", StringComparison.Ordinal) ? fresh : 0), name + " exit status");
    Require(File.ReadAllText(output) == (donated && reuse == 0 ? "reused=true\n" : ""), name + " output");
}

void Fixtures(bool precompiled)
{
    var download = Directory.CreateDirectory(Path.Combine(root, "tools " + precompiled)).FullName;
    var checkout = Path.Combine(root, "checkout " + precompiled);
    var directory = Path.Combine(download, VerificationSteps.Fixtures);
    var ready = Directory.CreateDirectory(Path.Combine(directory, "Extractor", "with spaces")).FullName;
    var source = Path.Combine(ready, "tool.dll");
    var target = Path.Combine(checkout, "Extractor/bin/with spaces/tool.dll");
    var ordinary = Directory.CreateDirectory(Path.Combine(download, "Extractor/bin")).FullName;
    var examples = Directory.CreateDirectory(Path.Combine(download, "Examples/Assembly/bin")).FullName;
    var assembly = Path.Combine(examples, "Examples.dll");
    File.WriteAllText(assembly, "example");
    File.WriteAllText(Path.Combine(ordinary, "ordinary.dll"), "ordinary");
    File.WriteAllText(source, "original");
    var list = Path.Combine(directory, "checksums.sha256");
    var rows = VerificationSteps.Checksums(download, directory, ordinary, examples);
    File.WriteAllLines(list, rows);
    var sha = Convert.ToHexStringLower(SHA256.HashData(File.ReadAllBytes(list)));
    void Authenticate() => VerificationSteps.Authenticate(download, checkout, sha, precompiled);
    File.AppendAllText(list, "extra row");
    Reject(Authenticate, "Accepted a changed checksum list");
    File.WriteAllLines(list, rows);
    File.WriteAllText(source, "modified");
    Reject(Authenticate, "Accepted different executable bytes");
    File.WriteAllText(source, "original");
    File.Delete(assembly);
    Reject(Authenticate, "Accepted a missing example assembly");
    File.WriteAllText(assembly, "example");
    var extra = Path.Combine(download, "Directory.Build.targets");
    File.WriteAllText(extra, "");
    Reject(Authenticate, "Accepted an entry outside the tool directories");
    File.Delete(extra);
    Require(!Directory.Exists(checkout), "Changed the checkout before authenticating the tools");
    Authenticate();
    Require(File.Exists(Path.Combine(checkout, "Extractor/bin/ordinary.dll")), "Missing ordinary build");
    Require(precompiled ? File.ReadAllText(target) == "original" : !File.Exists(target), "Wrong extractor build");
}

void Extractors()
{
    int Extract(string[] command)
    {
        Directory.CreateDirectory(command[^1]);
        File.WriteAllText(Path.Combine(command[^1], "Extracted.lean"), "code");
        File.WriteAllText(Path.Combine(command[^1], "Symbols.lean"), "symbols");
        return 0;
    }
    Require(VerificationSteps.CompareExtractors(Extract) == 0, "Identical outputs differ");
    Require(VerificationSteps.CompareExtractors(_ => 19) == 19, "Ignored extractor failure");
    Reject(() => VerificationSteps.CompareExtractors(command =>
    {
        Extract(command);
        File.AppendAllText(Path.Combine(command[^1], "Symbols.lean"), command[0]);
        return 0;
    }), "Accepted different symbols");
}

void Coverage()
{
    File.WriteAllText(output, "");
    VerificationSteps.Coverage(root, output);
    Require(File.ReadAllText(output) == "", "Missing coverage summary changed the report");
    File.WriteAllText(Path.Combine(root, "summary.md"), "compiler");
    File.WriteAllText(Path.Combine(root, "changes.txt"), "diff");
    VerificationSteps.Coverage(root, output);
    Require(File.ReadAllText(output) == "compiler\n```text\ndiff\n```\n", "Incomplete coverage summary");
}

// A literal YAML block ends at the first line that drops below the block's indentation.
static string Block(string yaml, string header, string indent) => string.Join('\n', yaml.Split(header)[1].Split('\n')
    .TakeWhile(line => line.StartsWith(indent, StringComparison.Ordinal)).Select(line => line[indent.Length..]));

// Runs the workflow's own step text with a stand-in for dotnet, so no check is built.
void HelperChecks()
{
    var workflow = File.ReadAllText(".github/workflows/verification.yml").ReplaceLineEndings("\n");
    Require(workflow.Split("        env:\n          REPORT: *check-runner\n").Length == 3,
        "Both suite helper steps must reuse the report script in an explicit environment");
    var select = workflow[workflow.IndexOf("- name: Test verification helpers", StringComparison.Ordinal)..];
    var helpers = Block(select, "run: |\n", "          ");
    var commandsBeforeSelection = helpers.Split('\n');
    Require(commandsBeforeSelection.Contains("dotnet build scripts/CheckPublishedRelease.cs -c Release") &&
        commandsBeforeSelection.Contains("dotnet run --file scripts/TestReleasePublication.cs"),
        "Every verification run must build the release checker and run its offline tests");
    if (!OperatingSystem.IsLinux())
    {
        Console.WriteLine("SKIP concurrent helper checks: the steps use the Linux runner's xargs and flock");
        return;
    }
    var tools = Directory.CreateDirectory(Path.Combine(root, "stand-in")).FullName;
    void StandIn(string name, string body)
    {
        var path = Path.Combine(tools, name);
        File.WriteAllText(path, "#!/bin/sh\n" + body);
        File.SetUnixFileMode(path, UnixFileMode.UserRead | UnixFileMode.UserExecute);
    }
    // With a processor for every check, none would be waiting to start when one fails.
    StandIn("nproc", "echo 2\n");
    // Concurrent writes longer than a pipe buffer interleave unless the reports exclude each other.
    const int lines = 20_000;
    StandIn("dotnet",
        $"echo \"$*\"\nseq {lines}\necho error >&2\n[ \"dotnet $*\" != \"$FAILING\" ] || exit 255\n");
    var printed = string.Concat(Enumerable.Range(1, lines).Select(line => line + "\n")) + "error\n";
    string Report(string command, int status) =>
        $"::group::{command}: exit status {status}\n{command["dotnet ".Length..]}\n{printed}::endgroup::\n";
    var environment = new Dictionary<string, string>
    {
        ["PATH"] = tools + Path.PathSeparator + Environment.GetEnvironmentVariable("PATH"),
        ["RUNNER_TEMP"] = root,
        ["REPORT"] = Block(workflow, "          REPORT: &check-runner |\n", "            ")
    };
    var step = Path.Combine(root, "helper step");
    (int Code, string Output) Run(string failing)
    {
        var start = new ProcessStartInfo("bash") { RedirectStandardOutput = true, ArgumentList = { "-e", step } };
        foreach (var item in environment) start.Environment[item.Key] = item.Value;
        start.Environment["FAILING"] = failing;
        using var process = Process.Start(start) ?? throw new IOException("Could not start bash.");
        var text = process.StandardOutput.ReadToEnd();
        process.WaitForExit();
        return (process.ExitCode, text);
    }
    var suiteHelpers = Block(workflow, "run: &suite-helper-checks |\n", "          ");
    foreach (var script in new[] { helpers, suiteHelpers })
    {
        File.WriteAllText(step, script);
        static string[] Commands(string text) => [.. text.Split('\n')
            .Where(line => line.Contains("dotnet ", StringComparison.Ordinal))
            .Select(line => line[line.IndexOf("dotnet ", StringComparison.Ordinal)..].TrimEnd('\''))];
        var commands = Commands(script);
        var alone = Commands(script[..script.IndexOf("xargs ", StringComparison.Ordinal)]);
        Require(commands.Length > 1 && !commands.Except(alone).Contains("dotnet run --file Tests/BatchInputs.cs"),
            "A check that edits the checkout runs beside checks that read it");
        foreach (var failing in commands.Prepend(""))
        {
            var reports = commands.Where(command => !alone.Contains(failing) || command == failing)
                .Select(command => Report(command, command == failing ? 255 : 0)).ToArray();
            var (code, output) = Run(failing);
            Require((code == 0) == (failing.Length == 0), "Wrong step result when this check fails: " + failing);
            Require(output.Length == reports.Sum(report => report.Length) && reports.All(output.Contains),
                "Missing or interleaved check output when this check fails: " + failing);
        }
    }
}

// These checks run before checkout and must work with the runner's extensionless temporary files.
void Bootstrap()
{
    var workflow = File.ReadAllText(".github/workflows/consumer.yml").ReplaceLineEndings("\n");
    var setup = File.ReadAllText(".github/actions/setup/action.yml").ReplaceLineEndings("\n");
    using var pin = JsonDocument.Parse(File.ReadAllText("global.json"));
    var version = pin.RootElement.GetProperty("sdk").GetProperty("version").GetString();
    Require(new[] { workflow, setup }.All(file => file.Contains($"dotnet-version: '{version}'")),
        "Bootstrap SDK differs from global.json");
    var identity = workflow.IndexOf("      - &identity", StringComparison.Ordinal);
    Require(identity >= 0 && identity < workflow.IndexOf("uses: actions/checkout@", StringComparison.Ordinal) &&
        workflow.Split("      - *identity\n      - *verifier").Length == 3 &&
        workflow.Contains("if: needs.plan.result != 'success'"), "Missing check before checkout");
    var source = workflow[identity..workflow.IndexOf("      - &verifier", StringComparison.Ordinal)];
    Require(source.Contains("id: verifier-source") && source.Contains("SOURCE: ${{ job.workflow_repository }}") &&
        source.Contains("REVISION: ${{ job.workflow_sha }}") && source.Contains("EXPECTED: ${{ inputs.revision }}"),
        "The called job must supply both verifier coordinates and check the optional pin");
    const string launcher = "shell: dotnet run --file \"{0}\"";
    const string location = "working-directory: ${{ runner.temp }}";
    Require(workflow.Split(launcher + "\n        " + location).Length == 3 &&
        setup.Contains(launcher + "\n      " + location), "Caller checkout can select the bootstrap SDK");
    File.WriteAllText(Path.Combine(root, "NuGet.Config"),
        "<configuration><packageSources><clear /></packageSources></configuration>");
    var caller = Directory.CreateDirectory(Path.Combine(root, "caller")).FullName;
    File.WriteAllText(Path.Combine(caller, "global.json"), """{"sdk":{"version":"0.0.1","rollForward":"disable"}}""");
    var script = Path.Combine(root, "runner script");
    var sha = new string('a', 40);
    var environment = new Dictionary<string, string>
    {
        ["GITHUB_WORKSPACE"] = caller, ["GITHUB_OUTPUT"] = output, ["EXPECTED"] = sha,
        ["SOURCE"] = "owner/repo", ["REVISION"] = sha, ["ID"] = "1", ["RUN"] = "2",
        ["MANIFEST"] = digest, ["ARCHIVE"] = digest
    };
    void Run(string label, string? failure = null)
    {
        File.Delete(output);
        var start = new ProcessStartInfo("dotnet")
        {
            WorkingDirectory = root, RedirectStandardOutput = true, RedirectStandardError = true
        };
        foreach (var item in new[] { "run", "--file", script }) start.ArgumentList.Add(item);
        foreach (var item in environment) start.Environment[item.Key] = item.Value;
        using var process = Process.Start(start) ?? throw new IOException("Could not start dotnet.");
        var stdout = process.StandardOutput.ReadToEndAsync();
        var stderr = process.StandardError.ReadToEndAsync();
        process.WaitForExit();
        var message = stdout.Result + stderr.Result;
        Require(failure is null ? process.ExitCode == 0 : process.ExitCode != 0 && message.Contains(failure),
            label + ": " + message);
        if (failure is not null) Require(!File.Exists(output), label + " published checkout inputs");
    }
    void CheckSource() => Require(File.ReadAllLines(output).SequenceEqual(["repository=owner/repo", "revision=" + sha]),
        "Checkout must use the repository and commit defining the job");
    File.WriteAllText(script, Block(workflow[identity..], "run: |\n", "          "));
    Run("complete library");
    CheckSource();
    environment["EXPECTED"] = new string('b', 40);
    Run("wrong verifier pin", "does not match the requested commit");
    environment["EXPECTED"] = "";
    foreach (var (key, value) in new[] { ("SOURCE", ""), ("SOURCE", "owner/repo\nextra=value"),
        ("SOURCE", "owner"), ("REVISION", "main"), ("REVISION", sha + "\n"), ("ID", "01"),
        ("RUN", ""), ("MANIFEST", digest.ToUpperInvariant()), ("ARCHIVE", digest + "\n") })
    {
        var original = environment[key];
        environment[key] = value;
        Run("bad " + key, key is "SOURCE" or "REVISION" ? "Missing called workflow" : "Expected a library ID");
        environment[key] = original;
    }
    foreach (var key in new[] { "ID", "RUN", "MANIFEST", "ARCHIVE" }) environment[key] = "";
    Run("no donated library");
    CheckSource();
    File.WriteAllText(script, Block(setup, "run: |\n", "        "));
    environment["GITHUB_ACTION_PATH"] = Path.GetFullPath(".github/actions/setup");
    environment["GITHUB_ENV"] = Path.Combine(root, "environment");
    environment["EXPECTED"] = "invalid";
    Run("wrong verifier revision", "does not match the requested commit");
    Require(!File.Exists(environment["GITHUB_ENV"]), "Published an unexpected revision");
    environment["EXPECTED"] = "";
    Run("identify verifier");
    Require(File.ReadAllText(environment["GITHUB_ENV"]).Contains("LEANCIL_REVISION="), "Missing revision");
}

try
{
    Preparation("without donor", false, false, 1, 1, 0);
    Preparation("replay", true, false, 0, 1, 1);
    Preparation("reviewed producer", true, true, 0, 1, 1);
    Preparation("incremental", true, false, 1, 0, 1);
    Preparation("clean", true, true, 1, 1, 0);
    Preparation("failed", true, false, 1, 1, 23);
    using var transcript = new StringWriter();
    var code = VerificationSteps.Dotnet([Assembly.GetExecutingAssembly().Location, "--child", root],
        TextWriter.Synchronized(transcript));
    Require(code == 19 && transcript.ToString().Contains("stdout " + root) &&
        transcript.ToString().Contains("stderr " + root), "Lost child output, argument or exit status");
    Fixtures(false);
    Fixtures(true);
    Extractors();
    Coverage();
    HelperChecks();
    Bootstrap();
    Console.WriteLine($"PASS all {checks} verification workflow checks");
}
finally
{
    Directory.Delete(root, recursive: true);
}
