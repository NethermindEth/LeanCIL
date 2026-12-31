using System.Text.Json;
using System.Text.RegularExpressions;

partial class Program
{
    [GeneratedRegex(@"Statement:\s+ExampleProof\.correctness :\s+CIL\.Extraction\.TranslationValid")]
    private static partial Regex StatementDisplayed { get; }

    /// <summary>
    /// The statement display of one request runs beside replay and audit, and its process executes initializers of
    /// the proof's imports. What such code changes must fail the request, and a request ends only after the display.
    /// </summary>
    static void CheckConsumerStatementDisplay(string[] args)
    {
        const string targetVariable = "LEANCIL_TEST_DISPLAY_TARGET", markerVariable = "LEANCIL_TEST_DISPLAY_MARKER";
        string[] cli = ["dotnet", args.FirstOrDefault() ?? ExtractorPath];
        var directory = At("artifacts/StatementDisplay-" + Guid.NewGuid().ToString("N")[..8]);
        var package = Path.Combine(directory, "Package");
        var sessions = Path.Combine(directory, "T");
        Directory.CreateDirectory(package);
        Directory.CreateDirectory(sessions);
        File.Copy(At("lean-toolchain"), Path.Combine(package, "lean-toolchain"));
        var revision = Run(["git", "rev-parse", "HEAD"]).Trim();
        File.WriteAllText(Path.Combine(package, "lakefile.toml"),
            "name = \"statement-display\"\n[[require]]\nname = \"leancil\"\ngit = " +
            JsonSerializer.Serialize(Root.Replace('\\', '/')) + "\nrev = " + JsonSerializer.Serialize(revision) +
            "\n[[lean_lib]]\nname = \"DisplayEffects\"\n");
        Run(["lake", "update"], package);
        // The delay outlasts replay and audit, so a run that does not wait for the display accepts the change.
        File.WriteAllText(Path.Combine(package, "DisplayEffects.lean"), $$"""
            import Lean
            initialize do
              let current <- IO.currentDir
              if current.toString.endsWith "certified-result-0" then
                if let some target <- IO.getEnv "{{targetVariable}}" then
                  IO.sleep 6000
                  IO.FS.withFile (current / ".." / target) .append fun file => file.putStr "-- changed\n"
                  if let some marker <- IO.getEnv "{{markerVariable}}" then IO.FS.writeFile marker "changed"
            """);
        var proof = Path.Combine(package, "Proof.lean");
        const string proofSource = """
            import Extracted
            import DisplayEffects
            namespace ExampleProof
            /-- The extracted program satisfies its translation evidence. -/
            theorem correctness : CIL.Extraction.TranslationValid Extracted.rawLayouts Extracted.computedLayouts
                Extracted.assemblies Extracted.platformDefinitions Extracted.methodEvidence Extracted.imports
                Extracted.program :=
              Extracted.translation_valid
            end ExampleProof
            """;
        File.WriteAllText(proof, proofSource);
        var output = Path.Combine(directory, "Extraction");
        var report = Path.Combine(output, "verified.json");
        var trace = ConsumerTraceDirectory.Create(directory, "Trace");
        Run([.. cli, "extract", At("Examples/Assembly/bin/Examples.dll"), "Arithmetic::Add(ulong,ulong)", output]);
        foreach (var name in new[] { "TEMP", "TMP", "TMPDIR" }) Environment.SetEnvironmentVariable(name, sessions);
        Environment.SetEnvironmentVariable("LEANCIL_DISABLE_SUCCESS_CACHE", "true");
        Environment.SetEnvironmentVariable("LEANCIL_TRACE_DIRECTORY", trace);

        (int Code, string Output) Verify()
        {
            var result = Execute([.. cli, "verify", output, "--proof", proof, "--proof-root", package]);
            if (Directory.EnumerateDirectories(sessions, "leancil-consumer-*").Any())
                throw new InvalidOperationException("Verification left a session behind: " + result.Output);
            return (result.Code, result.Output);
        }
        void Reject(string label, string target, string diagnostic)
        {
            var marker = Path.Combine(directory, label + ".txt");
            Environment.SetEnvironmentVariable(targetVariable, target);
            Environment.SetEnvironmentVariable(markerVariable, marker);
            try
            {
                var (code, text) = Verify();
                if (code != 1 || !text.Contains(diagnostic, StringComparison.Ordinal) || File.Exists(report))
                    throw new InvalidOperationException($"Expected '{diagnostic}' ({label}): {text}");
                if (!File.Exists(marker))
                    throw new InvalidOperationException("The run ended before its display did: " + label);
            }
            finally { Environment.SetEnvironmentVariable(targetVariable, null); }
        }

        var (verified, printed) = Verify();
        if (verified != 0 || !File.Exists(report) ||
            !StatementDisplayed.IsMatch(printed))
            throw new InvalidOperationException("The verified statement was not displayed: " + printed);
        var stages = Directory.EnumerateFiles(trace, "*.jsonl").SelectMany(File.ReadLines)
            .Select(line => JsonSerializer.Deserialize<JsonElement>(line)).ToArray();
        (DateTime Start, DateTime End) Span(Func<string, bool> named)
        {
            var stage = stages.Single(item => named(item.GetProperty("stage").GetString()!));
            var start = stage.GetProperty("startedAtUtc").GetDateTime();
            return (start, start.AddSeconds(stage.GetProperty("durationSeconds").GetDouble()));
        }
        var display = Span(name => name.EndsWith("LeanCILStatement.lean", StringComparison.Ordinal));
        var replay = Span(name => name == "Joint kernel replay of consumer proof and dependencies");
        if (display.Start >= replay.End)
            throw new InvalidOperationException("The statement display waited for replay and audit.");
        Console.WriteLine("PASS the statement is displayed beside replay and audit");

        Reject("source", "DisplayEffects.lean", "Sources changed in the fresh consumer build");
        Reject("artifact", ".lake/build/lib/lean/LeanCILProof.olean.private",
            "Compiled artifacts changed during consumer verification");
        Console.WriteLine("PASS a source or artifact changed by the display's process fails the request");

        File.WriteAllText(proof, proofSource.Replace("namespace ExampleProof",
            "namespace ExampleProof\naxiom unproved : False", StringComparison.Ordinal)
            .Replace("  Extracted.translation_valid", "  unproved.elim", StringComparison.Ordinal));
        Reject("axiom", "DisplayEffects.lean", "Unapproved proof axioms: ExampleProof.unproved");
        Console.WriteLine("PASS a rejected proof is reported after its display ended and leaves no session");
    }
}
