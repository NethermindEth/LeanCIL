using System.Globalization;
using System.Reflection;

partial class Program
{
    // Model en-US, sv-SE and ar-EG even on machines without installed locale data.
    static void CheckNumberFormats(string[] extract, string directory, string? proof = null)
    {
        const string baseDirectory = "APP_CONTEXT_BASE_DIRECTORY";
        var previousBase = AppContext.GetData(baseDirectory);
        var module = Path.Combine(directory, "Extracted.lean");
        var expectedModule = Sha(module);
        var expectedProof = proof is null ? null : Sha(proof);
        var original = CultureInfo.CurrentCulture;
        var encoding = Console.OutputEncoding;
        try
        {
            // The in-process CLI resolves the framework for typed imports beside the tool.
            var tool = Path.GetFullPath(ExtractorPath);
            AppContext.SetData(baseDirectory, Path.GetDirectoryName(tool) + Path.DirectorySeparatorChar);
            var run = Assembly.LoadFrom(tool).EntryPoint!.CreateDelegate<Func<string[], int>>();
            foreach (var sign in new[] { "\u2212", "\u061c-", "-" })
            {
                var culture = (CultureInfo)CultureInfo.InvariantCulture.Clone();
                culture.NumberFormat.NegativeSign = sign;
                CultureInfo.CurrentCulture = culture;
                if (run(extract) != 0 || Sha(module) != expectedModule)
                    throw new InvalidOperationException("The negative sign changed the extracted Lean.");
                if (CultureInfo.CurrentCulture != culture)
                    throw new InvalidOperationException("Extraction changed the caller's culture.");
                if (proof is null) continue;
                File.Delete(proof);
                if (run(["new-proof", directory, proof]) != 0 || Sha(proof) != expectedProof)
                    throw new InvalidOperationException("The negative sign changed the proof outline.");
                if (CultureInfo.CurrentCulture != culture)
                    throw new InvalidOperationException("Outlining changed the caller's culture.");
            }
        }
        finally
        {
            AppContext.SetData(baseDirectory, previousBase);
            CultureInfo.CurrentCulture = original;
            Console.OutputEncoding = encoding;
        }
        Console.WriteLine($"PASS identical Lean under three negative signs for {Path.GetFileName(directory)}");
    }
}
