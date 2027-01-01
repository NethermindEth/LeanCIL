#!/usr/bin/env dotnet
#:property PublishAot=false
#:property AssemblyName=LeanCIL.SourceDiagnosticTests
#:project ../SourceDiagnostics/Nethermind.LeanCIL.SourceDiagnostics.csproj

using System.Diagnostics;
using System.Reflection;
using System.Runtime.CompilerServices;
using System.Security.Cryptography;
using System.Text.Json;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;
using Microsoft.CodeAnalysis.Diagnostics;
using Microsoft.CodeAnalysis.Text;
using Nethermind.LeanCIL.SourceDiagnostics;

string? extractor = args switch
{
    [] => null,
    ["--admission", var path] => Path.GetFullPath(path),
    _ => throw new ArgumentException("Expected [--admission path/to/Nethermind.LeanCIL.dll]")
};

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
        public static int Box(int left, int right) => left + right;
        public static object Box(long other) => other;
        public static object Box<T>(T item) where T : struct => item;
        public static int Variable(int value, __arglist) => value;
        public static int CollisionA(int value) => value;
        public static System.Collections.Generic.List<int>.Enumerator CollisionB(int value)
        {
            _ = (object)value;
            return default;
        }
        public static object Cast(short value) => (object)value;
        public static Func<int> Capture(int seed) => () => seed;
        public Func<int> Read() => () => Current;
        public static Func<int, Func<int>> Nested() => offset => () => offset;
        public static int Anonymous(int seed)
        {
            Func<int> read = delegate { return seed; };
            return read();
        }
        public static Func<long> Anonymous(long seed) => delegate { return seed; };
        public static Func<int, Func<int>> NestedDelegate() =>
            delegate(int offset) { return delegate { return offset; }; };
        public static int Recover(int divisor)
        {
            int result = 0;
            try { result = 10 / divisor; }
            catch (DivideByZeroException) { result = -1; }
            finally { result++; }
            return result;
        }
        public static int Filter(int divisor)
        {
            try { return 10 / divisor; }
            catch (Exception) when (divisor == 0) { return -1; }
        }
        public static int FilterCall(int divisor)
        {
            try { return 10 / divisor; }
            catch (System.Exception) when (Environment.TickCount == divisor) { return -1; }
        }
        public static object Config(int input)
        {
    #if DEBUG
            return input + 1;
    #else
            return "release";
    #endif
        }
        public Func<int> ConfigDelegate(int input)
        {
    #if DEBUG
            Func<int> capture = delegate() { return Current + input; };
            return capture;
    #else
            return static delegate() { return 0; };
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
    M:Fixture.Input.Box(System.Int32,System.Int32)
    M:Fixture.Input.Box``1(``0)
    M:Fixture.Input.CollisionB(System.Int32)
    M:Fixture.Input.Cast(System.Int16)
    M:Fixture.Input.Capture(System.Int32)
    M:Fixture.Input.Read
    M:Fixture.Input.Nested
    M:Fixture.Input.Anonymous(System.Int32)
    M:Fixture.Input.NestedDelegate
    M:Fixture.Input.Recover(System.Int32)
    M:Fixture.Input.Filter(System.Int32)
    M:Fixture.Input.FilterCall(System.Int32)
    M:Fixture.Input.Config(System.Int32)
    M:Fixture.Input.ConfigDelegate(System.Int32)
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

// Check the analyzer's effect on assembly bytes or run admission on the same SDK output.
static string CheckBuild(OptimizationLevel level, List<Finding> expected, string? extractor,
    [CallerFilePath] string script = "")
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
        string framework = level == OptimizationLevel.Debug || extractor is not null ? "net11.0" : "net10.0";
        byte[] Build(bool enabled, IEnumerable<Finding> warnings)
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
                .Where(item => item.GetProperty("ruleId").GetString()!.StartsWith("LCIL", StringComparison.Ordinal))
                .Select(item => (item.GetProperty("ruleId").GetString()!, item.GetProperty("properties")
                    .GetProperty("customProperties").GetProperty("documentationId").GetString())).Order().ToArray();
            if (!actual.SequenceEqual(warnings.Select(finding => (finding.Id, finding.DocumentationId)).Order()))
                throw new InvalidOperationException($"Unexpected {level} SDK diagnostics: {string.Join(", ", actual)}");
            return File.ReadAllBytes(Path.Combine(directory.FullName, "out", "Fixture.dll"));
        }
        var compiled = Build(true, expected);
        if (extractor is not null) CheckAdmission(level, directory.FullName, compiled, extractor, expected);
        else if (!compiled.AsSpan().SequenceEqual(Build(false, [])))
            throw new InvalidOperationException($"The analyzer changed the emitted {level} assembly.");
        return Convert.ToHexStringLower(SHA256.HashData(compiled));
    }
    finally
    {
        directory.Delete(recursive: true);
    }
}

static string Digest(byte[] bytes) => Convert.ToHexStringLower(SHA256.HashData(bytes));

static IEnumerable<JsonElement> Sites(JsonElement result) => result.GetProperty("blockers").EnumerateArray()
    .SelectMany(blocker => blocker.GetProperty("sites").EnumerateArray());

static void CheckUnavailable(JsonElement located, JsonElement result, string expected)
{
    if (!JsonElement.DeepEquals(result.GetProperty("entries"), located.GetProperty("entries")) ||
        Sites(result).Any(site => site.GetProperty("symbolStatus").GetString() != expected ||
            site.GetProperty("source").ValueKind != JsonValueKind.Null ||
            site.GetProperty("sourceSpan").ValueKind != JsonValueKind.Null))
        throw new InvalidOperationException($"Expected unchanged admission and no locations for status {expected}.");
}

static void CheckLocations(OptimizationLevel level, string directory, JsonElement located, JsonElement stripped,
    Assembly assembly, List<Finding> warnings)
{
    CheckUnavailable(located, stripped, "missing");
    if (located.GetProperty("symbols").GetString() == "none")
        throw new InvalidOperationException($"The {level} build has no symbols.");
    if (level == OptimizationLevel.Debug)
    {
        if (Sites(located).Any()) throw new InvalidOperationException("Debug produced a blocker site.");
        return;
    }
    var box = assembly.GetType("Fixture.Input")!.GetMethod("Box", [typeof(int)])!;
    var boxing = Sites(located).Single(site => site.GetProperty("methodToken").GetInt32() == box.MetadataToken &&
        site.GetProperty("instruction").GetString()?.Contains(": box ", StringComparison.Ordinal) == true);
    var span = boxing.GetProperty("sourceSpan");
    var warning = warnings.Single(item => item.DocumentationId == "M:Fixture.Input.Box(System.Int32)");
    var position = SourceText.From(source).Lines.GetLinePositionSpan(warning.Span);
    if (boxing.GetProperty("mvid").GetGuid() != box.Module.ModuleVersionId ||
        boxing.GetProperty("assemblySha256").GetString() != located.GetProperty("assemblySha256").GetString() ||
        boxing.GetProperty("symbolStatus").GetString() != "matched" ||
        span.GetProperty("checksum").GetString() != Digest(File.ReadAllBytes(Path.Combine(directory, "Fixture.cs"))))
        throw new InvalidOperationException($"The boxing site has a different source or module: {boxing}");
    if (span.GetProperty("startLine").GetInt32() != position.Start.Line + 1 ||
        span.GetProperty("startColumn").GetInt32() != position.Start.Character + 1 ||
        span.GetProperty("endLine").GetInt32() != position.End.Line + 1 ||
        span.GetProperty("endColumn").GetInt32() != position.End.Character + 1)
        throw new InvalidOperationException($"The boxing instruction differs from the source warning: {boxing}");
}

static void CheckAdmission(OptimizationLevel level, string directory, byte[] compiled, string extractor,
    List<Finding> warnings)
{
    var manifest = Path.Combine(directory, "manifest.json");
    JsonElement Run(params (string Signature, string Profile)[] selected)
    {
        File.WriteAllText(manifest, JsonSerializer.Serialize(new
        {
            entries = selected.Select(item => new { signature = item.Signature, profile = item.Profile })
        }));
        var start = new ProcessStartInfo("dotnet")
        {
            WorkingDirectory = directory, UseShellExecute = false,
            ArgumentList = { extractor, "blockers", "out/Fixture.dll", "--manifest", manifest }
        };
        using var process = Process.Start(start)!;
        process.WaitForExit();
        if (process.ExitCode != 0) throw new InvalidOperationException($"Admission failed ({level}).");
        return JsonSerializer.Deserialize<JsonElement>(File.ReadAllBytes(Path.Combine(directory, "blockers.json")));
    }
    const string add = "Fixture.Input::Box(int,int)";
    (string Signature, string Profile)[] methods =
    [
        ("Fixture.Input::Box(int)", "scalar"), (add, "scalar"), (add, "arm64-advsimd"),
        ("Fixture.Input::Config(int)", "scalar"), ("Fixture.Input::CollisionB(int)", "scalar"),
        ("Fixture.Input::Variable(int)", "scalar"), ("Fixture.Input::Anonymous(int)", "scalar"),
        ("Fixture.Input::Recover(int)", "scalar"), ("Fixture.Input::Filter(int)", "scalar"),
        ("Fixture.Input::FilterCall(int)", "scalar"), ("Fixture.Input::Missing(int)", "scalar")
    ];
    var located = Run(methods);
    var pdb = Path.Combine(directory, "out", "Fixture.pdb");
    if (level == OptimizationLevel.Release)
    {
        File.WriteAllBytes(pdb, [0, 1, 2]);
        CheckUnavailable(located, Run(methods), "unreadable");
    }
    File.Delete(pdb);
    var report = Run(methods);
    var assembly = Assembly.Load(compiled);
    var entries = report.GetProperty("entries");
    CheckLocations(level, directory, located, report, assembly, warnings);
    if (report.GetProperty("assemblySha256").GetString() != Digest(compiled) ||
        report.GetProperty("extractorSha256").GetString() != Digest(File.ReadAllBytes(extractor)) ||
        report.GetProperty("mvid").GetGuid() != assembly.ManifestModule.ModuleVersionId ||
        report.GetProperty("symbols").GetString() != "none")
        throw new InvalidOperationException("Admission must identify the same assembly and extractor without symbols.");
    var checkedCount = level == OptimizationLevel.Debug ? 0 : entries.GetArrayLength() - 1;
    foreach (var entry in entries.EnumerateArray().Skip(checkedCount))
    {
        if (entry.GetProperty("status").GetString() != "notChecked" ||
            entry.GetProperty("methodToken").ValueKind != JsonValueKind.Null ||
            entry.GetProperty("documentationId").ValueKind != JsonValueKind.Null ||
            entry.GetProperty("profileSha256").ValueKind != JsonValueKind.Null)
            throw new InvalidOperationException($"Unexpected match for unchecked entry {entry}");
    }
    if (level == OptimizationLevel.Debug) return;
    var input = assembly.GetType("Fixture.Input")!;
    if (entries[5].GetProperty("documentationId").ValueKind != JsonValueKind.Null ||
        entries[5].GetProperty("methodToken").GetInt32() != input.GetMethod("Variable")!.MetadataToken)
        throw new InvalidOperationException($"A vararg definition must remain unmatched: {entries[5]}");
    void Check(int index, string method, Type[] parameters, string status, bool warned)
    {
        var entry = entries[index];
        var id = $"M:Fixture.Input.{method}({string.Join(",", parameters.Select(type => type.FullName))})";
        var digest = entry.GetProperty("profileSha256").GetString()!;
        var profile = report.GetProperty("resolvedProfiles").GetProperty(digest);
        if (entry.GetProperty("status").GetString() != status ||
            entry.GetProperty("methodToken").GetInt32() != input.GetMethod(method, parameters)!.MetadataToken ||
            entry.GetProperty("documentationId").GetString() != id ||
            warnings.Any(warning => warning.DocumentationId == id) != warned ||
            profile.GetProperty("Name").GetString() != entry.GetProperty("profile").GetString() ||
            digest != Digest(JsonSerializer.SerializeToUtf8Bytes(profile)))
            throw new InvalidOperationException($"Unexpected identity for {id}: {entry}");
    }
    Check(0, "Box", [typeof(int)], "blocked", warned: true);
    Check(1, "Box", [typeof(int), typeof(int)], "admitted", warned: false);
    Check(2, "Box", [typeof(int), typeof(int)], "admitted", warned: false);
    Check(3, "Config", [typeof(int)], "blocked", warned: false);
    Check(4, "CollisionB", [typeof(int)], "blocked", warned: true);
    Check(6, "Anonymous", [typeof(int)], "blocked", warned: true);
    Check(7, "Recover", [typeof(int)], "admitted", warned: false);
    Check(8, "Filter", [typeof(int)], "blocked", warned: true);
    Check(9, "FilterCall", [typeof(int)], "blocked", warned: true);
    var constructs = report.GetProperty("blockers").EnumerateArray().ToDictionary(
        blocker => blocker.GetProperty("id").GetString()!, blocker => blocker.GetProperty("construct").GetString()!);
    IEnumerable<string> Blockers(int index) => entries[index].GetProperty("blockers").EnumerateArray()
        .Select(id => constructs[id.GetString()!]).Order(StringComparer.Ordinal);
    string[] filter = ["Unsupported exception clause: filter", "Unsupported instruction: endfilter",
        "Unsupported type test: isinst System.Exception"];
    if (!Blockers(8).SequenceEqual(filter) || !Blockers(9).SequenceEqual(
        ["Rejected external call: System.Int32 System.Environment::get_TickCount()", .. filter]))
        throw new InvalidOperationException($"Unexpected filter blockers: {entries[8]}, {entries[9]}");
    if (entries[1].GetProperty("profileSha256").GetString() == entries[2].GetProperty("profileSha256").GetString())
        throw new InvalidOperationException("Different profiles must have distinct identities for the same MethodDef.");

    // Replacing the capabilities behind a single file and name must change the resolved profile identity.
    string? previous = null;
    foreach (var index in new[] { 1, 2 })
    {
        var original = entries[index].GetProperty("profileSha256").GetString()!;
        var template = report.GetProperty("resolvedProfiles").GetProperty(original);
        var fields = template.EnumerateObject().ToDictionary(p => JsonNamingPolicy.CamelCase.ConvertName(p.Name),
            p => p.Value);
        fields["name"] = JsonSerializer.SerializeToElement("target");
        File.WriteAllText(Path.Combine(directory, "target.json"), JsonSerializer.Serialize(fields));
        var custom = Run((add, "@target.json"));
        var entry = custom.GetProperty("entries")[0];
        var digest = entry.GetProperty("profileSha256").GetString()!;
        var resolved = custom.GetProperty("resolvedProfiles").GetProperty(digest);
        if (entry.GetProperty("status").GetString() != "admitted" || digest == previous ||
            digest != Digest(JsonSerializer.SerializeToUtf8Bytes(resolved)) ||
            resolved.GetProperty("Name").GetString() != "target" ||
            resolved.GetProperty("Architecture").GetString() != fields["architecture"].GetString())
            throw new InvalidOperationException($"Wrong custom profile: {entry}");
        previous = digest;
    }

    // Two IL overloads can differ only by return type. Their documentation IDs then collide.
    var changed = compiled.ToArray();
    var offset = changed.AsSpan().IndexOf("CollisionB\0"u8);
    "CollisionA\0"u8.CopyTo(changed.AsSpan(offset));
    File.WriteAllBytes(Path.Combine(directory, "out", "Fixture.dll"), changed);
    var lambda = input.GetNestedTypes(BindingFlags.NonPublic)
        .SelectMany(type => type.GetMethods(BindingFlags.Instance | BindingFlags.NonPublic | BindingFlags.Public))
        .Single(method => method.Name.StartsWith("<Nested>", StringComparison.Ordinal) &&
            method.GetParameters().Length == 1);
    var owner = lambda.DeclaringType!.FullName!.Replace('+', '/');
    var collision = Run(("System.Int32 Fixture.Input::CollisionA(System.Int32)", "scalar"),
        ($"{owner}::{lambda.Name}(int)", "scalar"));
    var selected = collision.GetProperty("entries")[0];
    if (collision.GetProperty("mvid").GetGuid() != assembly.ManifestModule.ModuleVersionId ||
        collision.GetProperty("assemblySha256").GetString() != Digest(changed) || Digest(changed) == Digest(compiled) ||
        selected.GetProperty("methodToken").GetInt32() != input.GetMethod("CollisionA")!.MetadataToken ||
        selected.GetProperty("documentationId").ValueKind != JsonValueKind.Null)
        throw new InvalidOperationException("The changed assembly must retain a token but leave its XML ID unmatched.");
    var generated = collision.GetProperty("entries")[1];
    if (generated.GetProperty("methodToken").GetInt32() != lambda.MetadataToken ||
        generated.GetProperty("documentationId").ValueKind != JsonValueKind.Null)
        throw new InvalidOperationException($"Generated code should have no source ID: {generated}");
}

static Finding At(string id, string prefix, string token, string method)
{
    int index = source.IndexOf(prefix + token, StringComparison.Ordinal);
    if (index < 0) throw new InvalidOperationException("Missing fixture expression " + prefix + token);
    return new(id, new TextSpan(index + prefix.Length, token.Length), "M:Fixture.Input." + method);
}

static async Task Expect(CompilationWithAnalyzers driver, params Finding[] expected)
{
    var tree = driver.Compilation.SyntaxTrees.Single();
    var reports = await driver.GetAnalyzerDiagnosticsAsync();
    var actual = reports.Select(report => new Finding(report.Id, report.Location.SourceSpan,
            report.Properties.GetValueOrDefault("documentationId")))
        .OrderBy(finding => finding.Span.Start);
    if (reports.Any(report => report.Severity != DiagnosticSeverity.Warning || report.Location.SourceTree != tree) ||
        !actual.SequenceEqual(expected))
        throw new InvalidOperationException($"Expected {string.Join(", ", expected.AsEnumerable())}. " +
            $"Received {string.Join(", ", reports)}.");
}

var assemblies = new HashSet<string>(StringComparer.Ordinal);
foreach (var level in new[] { OptimizationLevel.Debug, OptimizationLevel.Release })
{
    var compilation = Compile(level);
    var selected = Analyze(compilation, targets);
    List<Finding> expected =
    [
        At("LCIL0001", "First = ", "initial", "#ctor(System.Int32)"),
        At("LCIL0001", "IValue.Read(long value) => ", "value", "Fixture#IValue#Read(System.Int64)"),
        At("LCIL0001", "=> ", "number", "Box(System.Int32)"),
        At("LCIL0001", "=> ", "item", "Box``1(``0)"),
        At("LCIL0001", "_ = ", "(object)value", "CollisionB(System.Int32)"),
        At("LCIL0001", "=> ", "(object)value", "Cast(System.Int16)"),
        At("LCIL0002", "Capture(int seed) => () ", "=>", "Capture(System.Int32)"),
        At("LCIL0002", "Read() => () ", "=>", "Read"),
        At("LCIL0002", "offset => () ", "=>", "Nested"),
        At("LCIL0002", "Func<int> read = ", "delegate", "Anonymous(System.Int32)"),
        At("LCIL0002", "delegate(int offset) { return ", "delegate", "NestedDelegate"),
        At("LCIL0003", "catch (Exception) ", "when", "Filter(System.Int32)"),
        At("LCIL0003", "catch (System.Exception) ", "when", "FilterCall(System.Int32)")
    ];
    if (level == OptimizationLevel.Debug)
    {
        expected.Add(At("LCIL0001", "return ", "input + 1", "Config(System.Int32)"));
        expected.Add(At("LCIL0002", "capture = ", "delegate", "ConfigDelegate(System.Int32)"));
    }
    await Expect(selected, [.. expected]);
    await Expect(Analyze(compilation, null));
    await Expect(Analyze(compilation, "M:Fixture.Input.box(System.Int32)"));
    await Expect(Analyze(compilation, "M:Fixture.Input.Box(System.Int64)"),
        At("LCIL0001", "=> ", "other", "Box(System.Int64)"));
    await Expect(Analyze(compilation, "M:Fixture.Input.Anonymous(System.Int64)"),
        At("LCIL0002", "Anonymous(long seed) => ", "delegate", "Anonymous(System.Int64)"));
    if (!assemblies.Add(CheckBuild(level, expected, extractor)))
        throw new InvalidOperationException("Debug and Release builds reused the same assembly.");
    Console.WriteLine(extractor is null ? $"PASS {level} source diagnostics and unchanged assembly bytes" :
        $"PASS {level} source diagnostics and compiled admission identity");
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

readonly record struct Finding(string Id, TextSpan Span, string? DocumentationId);

sealed class Selection(string path, string targets, Action? onRead = null) : AdditionalText
{
    public override string Path => path;
    public override SourceText GetText(CancellationToken cancellationToken)
    {
        onRead?.Invoke();
        return SourceText.From(targets);
    }
}
