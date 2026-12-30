#!/usr/bin/env dotnet
#:property PublishAot=false
#:property AssemblyName=LeanCIL.SourceDiagnosticTests
#:project ../SourceDiagnostics/Nethermind.LeanCIL.SourceDiagnostics.csproj

using System.Diagnostics;
using System.Runtime.CompilerServices;
using System.Text.Json;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;
using Microsoft.CodeAnalysis.Diagnostics;
using Microsoft.CodeAnalysis.Text;
using Nethermind.LeanCIL.SourceDiagnostics;

const string source = """
    using System;
    namespace Fixture;
    public interface IValue { object Read(long value); }
    public sealed class Input : IValue
    {
        public int Current { get; set; }
        public object First { get; }
        public Input(int initial) => First = initial;
        object IValue.Read(long value) => value;
        public static object Box(int number) => number;
        public static object Box(long other) => other;
        public static object Box<T>(T item) where T : struct => item;
        public static object Cast(short value) => (object)value;
        public static Func<int> Capture(int seed) => () => seed;
        public Func<int> Read() => () => Current;
        public static Func<int, Func<int>> Nested() => offset => () => offset;
        public static int Filter(int divisor)
        {
            try { return 10 / divisor; }
            catch (Exception) when (divisor == 0) { return -1; }
        }
        public static object Config(int input)
        {
    #if DEBUG
            return input + 1;
    #else
            return "release";
    #endif
        }
        public static Func<int, int> Ordinary()
        {
            try { return value => value + 1; }
            catch (Exception) { return static value => value; }
        }
        public static object Unselected(int ignored) => ignored;
    }
    """;

const string targets = """
    M:Fixture.Input.#ctor(System.Int32)
    M:Fixture.Input.Fixture#IValue#Read(System.Int64)
    M:Fixture.Input.Box(System.Int32)
    M:Fixture.Input.Box``1(``0)
    M:Fixture.Input.Cast(System.Int16)
    M:Fixture.Input.Capture(System.Int32)
    M:Fixture.Input.Read
    M:Fixture.Input.Nested
    M:Fixture.Input.Filter(System.Int32)
    M:Fixture.Input.Config(System.Int32)
    M:Fixture.Input.Ordinary
    """;

var core = MetadataReference.CreateFromFile(typeof(object).Assembly.Location);
var analyzer = new SourceDiagnosticsAnalyzer();
CSharpCompilation Compile(OptimizationLevel level)
{
    var parse = new CSharpParseOptions(preprocessorSymbols: level == OptimizationLevel.Debug ? ["DEBUG"] : []);
    var tree = CSharpSyntaxTree.ParseText(source, parse, "Fixture.cs");
    return CSharpCompilation.Create("Fixture", [tree], [core], new(OutputKind.DynamicallyLinkedLibrary,
        optimizationLevel: level, deterministic: true, concurrentBuild: false));
}

CompilationWithAnalyzers Analyze(Compilation compilation, string? selection, Action? onRead = null)
{
    var files = new List<AdditionalText> { new Selection("other.txt", "M:Fixture.Input.Unselected(System.Int32)") };
    if (selection is not null) files.Add(new Selection("LeanCIL.methods.txt", selection, onRead));
    return compilation.WithAnalyzers([analyzer], new AnalyzerOptions([.. files]));
}

// Compile a real project twice at the same source path. The second build has no analyzer reference.
static void CheckBuild(OptimizationLevel level, List<Finding> expected, [CallerFilePath] string script = "")
{
    var root = Path.GetDirectoryName(Path.GetDirectoryName(script))!;
    var directory = Directory.CreateDirectory(Path.Combine(root, "artifacts", $"diagnostics-{Guid.NewGuid():N}"));
    try
    {
        File.WriteAllText(Path.Combine(directory.FullName, "Fixture.cs"), source);
        File.WriteAllText(Path.Combine(directory.FullName, "LeanCIL.methods.txt"), targets);
        File.WriteAllText(Path.Combine(directory.FullName, "Fixture.csproj"), """
            <Project Sdk="Microsoft.NET.Sdk">
              <PropertyGroup>
                <TargetFrameworks>net10.0;net11.0</TargetFrameworks>
                <OutputPath>out/</OutputPath>
                <AppendTargetFrameworkToOutputPath>false</AppendTargetFrameworkToOutputPath>
                <ErrorLog>diagnostics.json</ErrorLog>
              </PropertyGroup>
              <ItemGroup Condition="'$(CheckMethods)' == 'true'">
                <AdditionalFiles Include="LeanCIL.methods.txt" />
                <ProjectReference Include="../../SourceDiagnostics/Nethermind.LeanCIL.SourceDiagnostics.csproj"
                                  OutputItemType="Analyzer" ReferenceOutputAssembly="false"
                                  SkipGetTargetFrameworkProperties="true"
                                  GlobalPropertiesToRemove="TargetFramework" />
              </ItemGroup>
            </Project>
            """);
        string framework = level == OptimizationLevel.Debug ? "net11.0" : "net10.0";
        byte[] Build(bool enabled, IEnumerable<string> warnings)
        {
            var start = new ProcessStartInfo("dotnet")
            {
                WorkingDirectory = directory.FullName,
                UseShellExecute = false,
                ArgumentList = { "build", "Fixture.csproj", "-c", level.ToString(), "-f", framework,
                    "-clp:ErrorsOnly", $"-p:CheckMethods={enabled}" }
            };
            if (!enabled) start.ArgumentList.Add("--no-incremental");
            using var process = Process.Start(start)!;
            process.WaitForExit();
            if (process.ExitCode != 0) throw new InvalidOperationException($"Fixture build failed ({level}).");
            var log = Path.Combine(directory.FullName, "diagnostics.json");
            using var report = JsonDocument.Parse(File.ReadAllBytes(log));
            var actual = report.RootElement.GetProperty("runs")[0].GetProperty("results").EnumerateArray()
                .Select(item => item.GetProperty("ruleId").GetString()!)
                .Where(id => id.StartsWith("LCIL", StringComparison.Ordinal)).Order().ToArray();
            if (!actual.SequenceEqual(warnings.Order()))
                throw new InvalidOperationException($"Unexpected {level} SDK diagnostics: {string.Join(", ", actual)}");
            return File.ReadAllBytes(Path.Combine(directory.FullName, "out", "Fixture.dll"));
        }
        var compiled = Build(true, expected.Select(finding => finding.Id));
        if (!compiled.AsSpan().SequenceEqual(Build(false, [])))
            throw new InvalidOperationException($"The analyzer changed the emitted {level} assembly.");
    }
    finally
    {
        directory.Delete(recursive: true);
    }
}

static Finding At(string id, string prefix, string token)
{
    int index = source.IndexOf(prefix + token, StringComparison.Ordinal);
    if (index < 0) throw new InvalidOperationException("Missing fixture expression " + prefix + token);
    return new(id, new TextSpan(index + prefix.Length, token.Length));
}

static async Task Expect(CompilationWithAnalyzers driver, params Finding[] expected)
{
    var tree = driver.Compilation.SyntaxTrees.Single();
    var reports = await driver.GetAnalyzerDiagnosticsAsync();
    var actual = reports.Select(report => new Finding(report.Id, report.Location.SourceSpan))
        .OrderBy(finding => finding.Span.Start);
    if (reports.Any(report => report.Severity != DiagnosticSeverity.Warning || report.Location.SourceTree != tree) ||
        !actual.SequenceEqual(expected))
        throw new InvalidOperationException($"Expected {string.Join(", ", expected.AsEnumerable())}. " +
            $"Received {string.Join(", ", reports)}.");
}

foreach (var level in new[] { OptimizationLevel.Debug, OptimizationLevel.Release })
{
    var compilation = Compile(level);
    var selected = Analyze(compilation, targets);
    List<Finding> expected =
    [
        At("LCIL0001", "First = ", "initial"),
        At("LCIL0001", "IValue.Read(long value) => ", "value"),
        At("LCIL0001", "=> ", "number"),
        At("LCIL0001", "=> ", "item"),
        At("LCIL0001", "=> ", "(object)value"),
        At("LCIL0002", "Capture(int seed) => () ", "=>"),
        At("LCIL0002", "Read() => () ", "=>"),
        At("LCIL0002", "offset => () ", "=>"),
        At("LCIL0003", "catch (Exception) ", "when")
    ];
    if (level == OptimizationLevel.Debug) expected.Add(At("LCIL0001", "return ", "input + 1"));
    await Expect(selected, [.. expected]);
    await Expect(Analyze(compilation, null));
    await Expect(Analyze(compilation, "M:Fixture.Input.box(System.Int32)"));
    await Expect(Analyze(compilation, "M:Fixture.Input.Box(System.Int64)"), At("LCIL0001", "=> ", "other"));
    CheckBuild(level, expected);
    Console.WriteLine($"PASS {level} source diagnostics, exact selection and unchanged assembly bytes");
}

using var cancel = new CancellationTokenSource();
var interrupted = Analyze(Compile(OptimizationLevel.Release), targets, cancel.Cancel);
try
{
    await interrupted.GetAnalyzerDiagnosticsAsync(cancel.Token);
    throw new InvalidOperationException("The analyzer completed after cancellation during target selection.");
}
catch (OperationCanceledException) when (cancel.IsCancellationRequested)
{
    Console.WriteLine("PASS cancellation during target selection");
}

readonly record struct Finding(string Id, TextSpan Span);

sealed class Selection(string path, string targets, Action? onRead = null) : AdditionalText
{
    public override string Path => path;
    public override SourceText GetText(CancellationToken cancellationToken)
    {
        onRead?.Invoke();
        return SourceText.From(targets);
    }
}
