#!/usr/bin/env dotnet
#:property PublishAot=false
#:include CI/ExampleStatements.cs

using System.ComponentModel;
using System.Diagnostics;
using System.Runtime.CompilerServices;
using System.Text;

// Show changed example contracts in a PR without compiling either revision's proof modules.
if (args is not [var first, var last])
    throw new ArgumentException("Usage: CompareExampleStatements.cs <base> <head>");

Console.OutputEncoding = Encoding.UTF8;
var root = Path.GetFullPath(Path.Combine(Path.GetDirectoryName(SourcePath())!, ".."));
var head = Commit(last);
var start = Git("merge-base", Commit(first), head).Trim();
var entries = Git("diff", "--name-status", "--no-renames", "-z", start, head, "--",
    ":(glob)Examples/Proofs/**/*.lean").Split('\0', StringSplitOptions.RemoveEmptyEntries);
Console.WriteLine($"Example statements from merge base {start} to {head}");
if (entries.Length == 0) return;

List<string> sources = [];
foreach (var entry in entries.Chunk(2))
{
    var path = entry[1];
    sources.Add(entry[0] == "A" ? "" : Git("cat-file", "blob", $"{start}:{path}"));
    sources.Add(entry[0] == "D" ? "" : Git("cat-file", "blob", $"{head}:{path}"));
}

ExampleStatements.Statement[]?[] parsed;
try
{
    parsed = ExampleStatements.Parse([.. sources], (query, folder) =>
        Run("lake", ["env", "lean", query], folder));
}
catch (Exception error) when (error is Win32Exception or InvalidOperationException)
{
    Console.Error.WriteLine($"Lean parser unavailable. {error.Message}");
    parsed = new ExampleStatements.Statement[]?[sources.Count];
}

for (var i = 0; i < entries.Length; i += 2)
{
    var path = entries[i + 1];
    var changes = ExampleStatements.Compare(parsed[i], parsed[i + 1]);
    if (changes is null)
    {
        Console.WriteLine($"{path} needs source review. Parsing or matching declarations failed.");
        Console.WriteLine(Git("--literal-pathspecs", "diff", "--no-renames", "--no-color", "--text",
            "--no-ext-diff", "--no-textconv", start, head, "--", path));
        continue;
    }

    if (changes.Length == 0) Console.WriteLine($"{path} has no changed theorem signatures.");
    foreach (var change in changes)
    {
        Console.WriteLine($"{path}  {change.name}");
        if (change.before is not null) Console.WriteLine($"- {change.before}");
        if (change.after is not null) Console.WriteLine($"+ {change.after}");
        foreach (var premise in change.addedPremises) Console.WriteLine($"  Possible added premise  {premise}");
    }
}

string Commit(string revision) => Git("rev-parse", "--verify", "--end-of-options", $"{revision}^{{commit}}").Trim();
string Git(params string[] arguments) => Run("git", arguments);

string Run(string command, string[] arguments, string? folder = null)
{
    ProcessStartInfo startInfo = new(command)
    {
        WorkingDirectory = root,
        UseShellExecute = false,
        RedirectStandardOutput = true,
        StandardOutputEncoding = Encoding.UTF8
    };
    if (folder is not null) startInfo.Environment[ExampleStatements.DirectoryVariable] = folder;
    foreach (var arg in arguments) startInfo.ArgumentList.Add(arg);
    using var process = Process.Start(startInfo) ?? throw new InvalidOperationException($"Could not start {command}");
    var output = process.StandardOutput.ReadToEnd();
    process.WaitForExit();
    if (process.ExitCode != 0)
        throw new InvalidOperationException($"{command} exited with {process.ExitCode}. {output}");
    return output;
}

static string SourcePath([CallerFilePath] string path = "") => path;
