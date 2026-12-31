using System.Text.Json;
using System.Text.RegularExpressions;

partial class Program
{
    [GeneratedRegex(@"Statement:\s+ExampleProof\.correctness :\s+CIL\.Extraction\.TranslationValid")]
    private static partial Regex StatementDisplayed { get; }

    /// <summary>
    /// The display process of `verify` executes initializers of the proof's imports. A source or compiled file that
    /// such code changes must fail the request, so the display has to end before the final comparison.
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
        File.WriteAllText(Path.Combine(package, "DisplayEffects.lean"), $$"""
            import Lean
            initialize do
              if <- System.FilePath.pathExists "LeanCILStatement.lean" then
                let some target <- IO.getEnv "{{targetVariable}}" | return
                let some marker <- IO.getEnv "{{markerVariable}}" | return
                for modules in System.SearchPath.parse ((<- IO.getEnv "LEAN_PATH").getD "") do
                  let file := modules / ".." / ".." / ".." / ".." / target
                  if <- file.pathExists then
                    IO.FS.withFile file .append fun handle => handle.putStr "-- changed\n"
                    IO.FS.writeFile marker "changed"
            """);
        var proof = Path.Combine(package, "Proof.lean");
        File.WriteAllText(proof, """
            import Extracted
            import DisplayEffects
            namespace ExampleProof
            /-- The extracted program satisfies its translation evidence. -/
            theorem correctness : CIL.Extraction.TranslationValid Extracted.rawLayouts Extracted.computedLayouts
                Extracted.assemblies Extracted.platformDefinitions Extracted.methodEvidence Extracted.imports
                Extracted.program :=
              Extracted.translation_valid
            end ExampleProof
            """);
        var output = Path.Combine(directory, "Extraction");
        var report = Path.Combine(output, "verified.json");
        Run([.. cli, "extract", At("Examples/Assembly/bin/Examples.dll"), "Arithmetic::Add(ulong,ulong)", output]);
        foreach (var name in new[] { "TEMP", "TMP", "TMPDIR" }) Environment.SetEnvironmentVariable(name, sessions);
        Environment.SetEnvironmentVariable("LEANCIL_DISABLE_SUCCESS_CACHE", "true");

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
                    throw new InvalidOperationException("The display did not run the initializer: " + label);
            }
            finally { Environment.SetEnvironmentVariable(targetVariable, null); }
        }

        var (verified, printed) = Verify();
        if (verified != 0 || !File.Exists(report) ||
            !StatementDisplayed.IsMatch(printed))
            throw new InvalidOperationException("The verified statement was not displayed: " + printed);
        Console.WriteLine("PASS a verified statement is displayed");

        Reject("source", "DisplayEffects.lean", "Sources changed during statement display");
        Reject("artifact", ".lake/build/lib/lean/LeanCILProof.olean",
            "Compiled artifacts changed during statement display");
        Console.WriteLine("PASS a source or artifact changed by the display's process fails the request");
    }
}