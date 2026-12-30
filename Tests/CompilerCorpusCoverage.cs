using System.Text.Json;
using Mono.Cecil;

partial class Program
{
    static readonly string[] CorpusLanguages = ["default", "14", "latest"];
    const string DefaultCorpusLanguage = "latest";

    static string CompileCorpus(string compiler, CompilerToolchain toolchain, string directory,
        string name, IEnumerable<string> sources, string language, IEnumerable<string>? extraReferences = null,
        bool executable = false)
    {
        Directory.CreateDirectory(directory);
        var assembly = Path.Combine(directory, name + ".dll");
        var response = Path.Combine(directory, name + ".rsp");
        var options = new List<string> { "/nologo", executable ? "/target:exe" : "/target:library",
            "/optimize+", "/debug-", "/unsafe+", "/nullable:enable", "/nostdlib+", "/out:" + Quote(assembly) };
        // Omitting the switch exercises the compiler's default, independently of the SDK's TFM policy.
        if (language != "default") options.Add("/langversion:" + language);
        File.WriteAllLines(response, options.Concat(sources.Select(Quote))
            .Concat(Directory.EnumerateFiles(toolchain.References, "*.dll")
                .Concat(extraReferences ?? []).Order(StringComparer.Ordinal).Select(path => "/reference:" + Quote(path))));
        Run(["dotnet", "exec", "--roll-forward", "Major", compiler, "@" + response]);
        return assembly;
    }

    static string Quote(string value) => "\"" + value.Replace('\\', '/') + "\"";

    static string[] CorpusSources(string directory) => Directory.EnumerateFiles(At(directory), "*.cs",
        SearchOption.AllDirectories).Where(path => !Path.GetRelativePath(At(directory), path)
            .Split(Path.DirectorySeparatorChar).Any(part => part is "obj" or "bin"))
        .Order(StringComparer.Ordinal).ToArray();

    static SortedDictionary<string, char> WholeCorpus(string compiler, CompilerToolchain toolchain,
        string directory, string language)
    {
        var results = new SortedDictionary<string, char>(StringComparer.Ordinal);
        var uncheckedEntries = new List<(string Assembly, string Signature, string Reason)>();
        Directory.CreateDirectory(directory);
        var attributes = Path.Combine(directory, "AssemblyInfo.cs");
        File.WriteAllText(attributes, """
            [assembly: System.Reflection.AssemblyVersion("1.0.0.0")]
            [assembly: System.Reflection.AssemblyConfiguration("Release")]
            [assembly: System.Runtime.Versioning.TargetFramework(".NETCoreApp,Version=v11.0")]
            """);
        var implicitUsings = Path.Combine(directory, "GlobalUsings.cs");
        File.WriteAllText(implicitUsings, """
            global using System;
            global using System.Collections.Generic;
            global using System.IO;
            global using System.Linq;
            global using System.Net.Http;
            global using System.Threading;
            global using System.Threading.Tasks;
            """);
        var library = CompileCorpus(compiler, toolchain, directory, "ImportFixture.Lib",
            CorpusSources("Tests/ContractImports/Lib").Append(attributes), language);
        var application = CompileCorpus(compiler, toolchain, directory, "ImportFixture.App",
            CorpusSources("Tests/ContractImports/App").Append(attributes), language, [library]);
        // The application is scanned twice: alone, and with its library pinned as an extracted reference.
        var scans = new (string Assembly, string Label, string[] References)[]
        {
            (CompileCorpus(compiler, toolchain, directory, "Examples",
                CorpusSources("Examples/Assembly").Append(attributes), language), "Examples", []),
            (library, "ImportFixture.Lib", []),
            (application, "ImportFixture.App", []),
            (application, "ImportFixture.App+ImportFixture.Lib", [library]),
            (CompileCorpus(compiler, toolchain, directory, "NativeProbe",
                CorpusSources("Tests/NativeProbe").Concat([attributes, implicitUsings]), language,
                [typeof(ModuleDefinition).Assembly.Location], executable: true), "NativeProbe", [])
        };
        foreach (var (assembly, label, references) in scans)
        {
            using var module = ModuleDefinition.ReadModule(assembly);
            var methods = module.GetTypes().SelectMany(type => type.Methods)
                .OrderBy(method => method.FullName, StringComparer.Ordinal).ToArray();
            var collisions = methods.CountBy(method => method.FullName, StringComparer.Ordinal)
                .Where(pair => pair.Value > 1).Select(pair => pair.Key).ToHashSet(StringComparer.Ordinal);
            var manifest = Path.Combine(directory, label + ".entries.json");
            var report = Path.Combine(directory, label + ".coverage.json");
            File.WriteAllText(manifest, JsonSerializer.Serialize(new
            {
                entries = methods.Select(method => new { signature = method.FullName, profile = "scalar" }),
                references
            }));
            Run(["dotnet", ExtractorPath, "blockers", assembly, "--manifest", manifest, "--output", report]);
            using var coverage = JsonDocument.Parse(File.ReadAllText(report));
            var entries = coverage.RootElement.GetProperty("entries");
            if (entries.GetArrayLength() != methods.Length)
                throw new InvalidDataException("Expected a coverage result for each method in " + label);
            foreach (var (method, entry) in methods.Zip(entries.EnumerateArray()))
            {
                var signature = method.FullName;
                if (entry.GetProperty("signature").GetString() != signature)
                    throw new InvalidDataException("Unexpected coverage result for " + signature);
                var status = entry.GetProperty("status").GetString();
                // Cecil omits generic arity. Neither overload can be selected by that spelling.
                if (collisions.Contains(signature))
                {
                    if (status != "notChecked")
                        throw new InvalidDataException("Expected an ambiguous selector for " + signature);
                    if (method.HasGenericParameters) signature += $" [arity {method.GenericParameters.Count}]";
                }
                if (status == "notChecked")
                    uncheckedEntries.Add((label, signature, entry.GetProperty("reason").GetString()!));
                results.Add(label + ":" + signature, status switch
                {
                    "admitted" => 'A', "blocked" => 'B', "notChecked" => 'N',
                    _ => throw new InvalidDataException("Unexpected coverage status: " + status)
                });
            }
            Console.WriteLine($"COVERAGE {label} {language}: " +
                coverage.RootElement.GetProperty("counts"));
        }
        File.WriteAllLines(Path.Combine(directory, "not-checked.tsv"),
            new[] { "assembly\tmethod\treason" }.Concat(uncheckedEntries.Select(entry =>
                $"{entry.Assembly}\t{entry.Signature}\t{entry.Reason.ReplaceLineEndings(" ")}")));
        foreach (var group in uncheckedEntries.GroupBy(entry => entry.Reason).OrderBy(group => group.Key))
            Console.WriteLine($"NOT CHECKED {language}: {group.Count()} methods: {group.Key}");
        return results;
    }

    static void CheckCoverageBaseline(string directory,
        SortedDictionary<string, SortedDictionary<string, char>> columns, bool update, bool advisory,
        bool allCompilers = false)
    {
        var methods = columns.Values.SelectMany(column => column.Keys).Distinct().Order(StringComparer.Ordinal);
        var lines = new[] { "method\t" + string.Join('\t', columns.Keys) }.Concat(methods.Select(method =>
            method + "\t" + string.Join('\t', columns.Values.Select(column => column.GetValueOrDefault(method, '-')))))
            .ToArray();
        File.WriteAllLines(Path.Combine(directory, "acceptance.tsv"), lines);
        File.WriteAllLines(Path.Combine(directory, "summary.md"),
            new[] { "# Compiler extraction coverage", "", "Admission is not proof success.", "",
                "| Compiler / language | Admitted | Blocked | Not checked |",
                "| --- | ---: | ---: | ---: |" }.Concat(columns.Select(column =>
                $"| {column.Key} | {column.Value.Values.Count(state => state == 'A')} | " +
                $"{column.Value.Values.Count(state => state == 'B')} | " +
                $"{column.Value.Values.Count(state => state == 'N')} |")));
        var baseline = At("Tests/CompilerCoverageBaseline.tsv");
        if (update)
        {
            if (!allCompilers)
                throw new ArgumentException("--update requires --all-compilers so the full baseline table stays complete.");
            File.WriteAllLines(baseline, lines);
        }
        var expected = File.ReadAllLines(baseline);
        var oldColumns = expected[0].Split('\t').Skip(1).ToArray();
        var previous = expected.Skip(1).Select(line => line.Split('\t'))
            .ToDictionary(fields => fields[0], fields => fields.Skip(1).ToArray(), StringComparer.Ordinal);
        var lost = new List<string>();
        var gained = new List<string>();
        var removed = new List<string>();
        foreach (var (column, actual) in columns)
        {
            var language = column[(column.IndexOf('/') + 1)..];
            var targetColumn = advisory ? CorpusCompilerVersions[^1] + "/" + language : column;
            var index = Array.IndexOf(oldColumns, targetColumn);
            if (index < 0) throw new InvalidDataException("Missing comparison baseline for " + targetColumn);
            foreach (var method in previous.Keys.Union(actual.Keys).Order(StringComparer.Ordinal))
            {
                var wasAdmitted = previous.TryGetValue(method, out var states) && index < states.Length &&
                    states[index] == "A";
                var exists = actual.TryGetValue(method, out var currentState);
                var admitted = exists && currentState == 'A';
                if (wasAdmitted && exists && !admitted) lost.Add(column + ": " + method);
                else if (wasAdmitted && !exists) removed.Add(column + ": " + method);
                else if (!wasAdmitted && admitted) gained.Add(column + ": " + method);
            }
        }
        File.WriteAllLines(Path.Combine(directory, "changes.txt"),
            lost.Select(method => "LOST " + method)
                .Concat(gained.Select(method => "GAINED " + method))
                .Concat(removed.Select(method => "REMOVED " + method)));
        Console.WriteLine($"{(advisory ? "Latest compiler" : "Pinned compiler")}: " +
            $"{lost.Count} lost, {gained.Count} gained, {removed.Count} removed admissions");
        if (lost.Count != 0) throw new InvalidOperationException(string.Join('\n', lost));
    }
}
