#!/usr/bin/env dotnet
#:property PublishAot=false
#:include CI/ElanInstaller.cs
#:include CI/ToolchainArchive.cs
#:include CI/ParallelZstandardStream.cs

using System.Diagnostics;
using System.Runtime.InteropServices;

// Measuring a local installation needs neither a GitHub job nor execution of the archived tools.
if (args is ["measure", var source, var installation])
{
    var work = Directory.CreateTempSubdirectory("leancil-measure-");
    try
    {
        var archive = Path.Combine(work.FullName, ToolchainArchive.Name);
        var timer = Stopwatch.StartNew();
        var sha = ToolchainArchive.Pack(source, installation, archive);
        Console.WriteLine($"Packed {new FileInfo(archive).Length} bytes in {timer.Elapsed.TotalSeconds:F3}s");
        timer.Restart();
        ToolchainArchive.Restore(archive, "lean-toolchain", sha, ToolchainArchive.Digest("lean-toolchain"),
            Path.Combine(work.FullName, "restored"));
        Console.WriteLine($"Restored in {timer.Elapsed.TotalSeconds:F3}s");
        Console.WriteLine($"Peak working set: {Process.GetCurrentProcess().PeakWorkingSet64} bytes");
    }
    finally
    {
        work.Delete(recursive: true);
    }
    return;
}

static string Input(string name) => Environment.GetEnvironmentVariable(name) is { Length: > 0 } value
    ? value : throw new InvalidDataException("Missing " + name);

var temp = Input("RUNNER_TEMP");
var home = Path.Combine(temp, "leancil-elan");
var bin = Path.Combine(home, "bin");
if (bin.IndexOfAny(['\r', '\n', Path.PathSeparator]) >= 0)
    throw new InvalidDataException("Unexpected runner temporary path.");
var runtime = RuntimeInformation.RuntimeIdentifier;
if (Environment.GetEnvironmentVariable("EXPECTED_RUNTIME") is { Length: > 0 } expected && runtime != expected)
    throw new PlatformNotSupportedException($"Expected {expected}, got {runtime}.");
Environment.SetEnvironmentVariable("ELAN_HOME", home);
Environment.SetEnvironmentVariable("PATH", bin + Path.PathSeparator + Environment.GetEnvironmentVariable("PATH"));

const string pin = "lean-toolchain";
switch (args)
{
    case ["install"]:
        if (Directory.Exists(home)) throw new IOException("Expected a fresh elan home.");
        await ElanInstaller.ForRuntime(runtime).Install(home);
        await ElanInstaller.Check(home, true, Task.Delay, ElanInstaller.Run);
        break;
    case ["pack"]:
        using (var timeout = new CancellationTokenSource(ElanInstaller.ToolTimeout))
        {
            var prefix = await ElanInstaller.Run(ElanInstaller.Executable(home, "lean"),
                ["--print-prefix"], timeout.Token);
            var digest = ToolchainArchive.Pack(home, prefix, Path.Combine(temp, ToolchainArchive.Name));
            File.AppendAllText(Input("GITHUB_OUTPUT"),
                $"sha256={digest}\npin-sha256={ToolchainArchive.Digest(pin)}\n");
        }
        return;
    case ["restore"]:
        ToolchainArchive.Restore(Path.Combine(temp, "lean-toolchain", ToolchainArchive.Name), pin,
            Input("TOOLCHAIN_SHA256"), Input("TOOLCHAIN_PIN_SHA256"), home);
        await ElanInstaller.Check(home, false, Task.Delay, ElanInstaller.Run);
        break;
    default:
        throw new ArgumentException("Expected install, pack, restore or measure <elan-home> <installed-prefix>.");
}

File.AppendAllText(Input("GITHUB_ENV"), $"ELAN_HOME={home}\n");
File.AppendAllText(Input("GITHUB_PATH"), bin + "\n");
