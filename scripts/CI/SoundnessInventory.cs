using System.Text.RegularExpressions;

/// <summary>The owners of verification guarantees and the coverage of executable operation families.</summary>
internal static class SoundnessInventory
{
    internal const string Document = "docs/SOUNDNESS-BOUNDARIES.md";
    internal const string TranslationScope = "Checks the emitted program against supplied evidence. " +
        "Full correspondence with raw CIL requires further proof.";

    static readonly string[] RequiredOwners =
    [
        "RawInstruction", "checkRegions", "checkArrayAddressOperand", "Instruction", "CIL.step", "CIL.Safety.step",
        "invoke",
        "runFaulting_relocate", "RunVisits", "Memory.Equivalent.run", "runFaulting_congr_region", "ProgramRenaming",
        "ExternalEffects", "Resumable.invoke", "Resumable.Ensures", "access",
        "TranslationValid", "MethodEvidenceValid.code_eq", "MethodEvidenceValid.modelsAgree",
        "MethodEvidenceValid.ofBody?", "decodedProgram?_eq_some", "TranslationValid.entry",
        "BodiesBound", "MetadataRowsBound", "ImportedLayoutsChecked.physical",
        "ReplayCheckedModules", "AuditOleans", "CheckContractInterfaces", "RequireImplementationImports",
        "VerifyFullImports", "ProvedContract",
        "runModel", "FeatureProfile.Valid", "AuthenticatedSuccess", "RequireCertifiedLibraryContents",
        "CopyCertifiedLibrary", "Schedule.step?", "recover",
        "accessedAddresses"
    ];

    // Constructor additions to these families need a coverage decision in the same change.
    static IEnumerable<string> Operations(string root)
    {
        string[] sources = ["Instructions", "IntegerArithmetic", "Features", "RuntimeModel", "VectorMemory",
            "ArgumentGuards", "Nullable", "ScalarIntrinsics", "SIMD/Intrinsics"];
        foreach (var source in sources)
        {
            var path = Path.Combine(root, "CIL", source + ".lean");
            var types = LeanSource.Operations(File.ReadAllText(path));
            foreach (var (type, cases) in types)
                foreach (var name in cases) yield return type + "." + name;
        }
    }

    internal static List<string> Check(string root, DocumentPage[] pages)
    {
        var inventory = pages.SingleOrDefault(page => Documentation.Relative(root, page.Path) == Document);
        return inventory is null ? [$"{Document}: missing soundness inventory"] :
            Problems(inventory.Prose, Operations(root), RequiredOwners);
    }

    // Documentation.CheckReferences checks local files, headings and named declarations.
    static bool LocalLink(string cell, bool source)
    {
        var link = Patterns.AnyLink.Match(cell);
        if (!link.Success || link.Length != cell.Length) return false;
        var target = link.Groups["target"].Value;
        if (target.Contains(':') || target.StartsWith('/') || target.Contains('\\')) return false;
        var file = target.Split('#')[0];
        return Path.GetExtension(file) is ".lean" or ".cs" ? file == target :
            !source && file.EndsWith(".md", StringComparison.Ordinal);
    }

    internal static List<string> Problems(IEnumerable<ProseLine> lines, IEnumerable<string> operations,
        IEnumerable<string> owners)
    {
        List<string> failures = [];
        var missing = operations.ToHashSet(StringComparer.Ordinal);
        var required = owners.ToHashSet(StringComparer.Ordinal);
        foreach (var line in lines)
        {
            var cells = line.Text.Split('|', StringSplitOptions.TrimEntries);
            if (cells.Length < 3 || cells[0] != "") continue;
            var location = $"{line.Document}:{line.Line}";
            if (Patterns.NamedLink.Match(cells[1]) is { Success: true } link)
            {
                var owner = link.Groups["label"].Value;
                if (!required.Remove(owner)) failures.Add($"{location}: unexpected or repeated owner {owner}");
                if (cells.Length != 6 || cells[2] == "" || cells[3] == "" ||
                    !LocalLink(cells[1], source: true) || !LocalLink(cells[4], source: false))
                    failures.Add($"{location}: {owner} needs a source, guarantee, assumptions and evidence link");
                if (owner == "TranslationValid" && cells[2] != TranslationScope)
                    failures.Add($"{location}: the ordinary certificate covers {TranslationScope}");
            }
            else if (cells[1].StartsWith('`'))
            {
                var type = cells[1].Trim('`');
                if (cells.Length != 5 || cells[2] is not ("Checked" or "Runtime" or "Target" or "Fault") ||
                    !Patterns.CodeSpan.IsMatch(cells[3]))
                {
                    failures.Add($"{location}: {type} needs a coverage and assumption classification");
                    continue;
                }
                foreach (Match span in Patterns.CodeSpan.Matches(cells[3]))
                {
                    var name = type + "." + span.Groups["span"].Value;
                    if (!missing.Remove(name)) failures.Add($"{location}: unknown or repeated operation {name}");
                }
            }
        }
        failures.AddRange(required.Select(name => $"{Document}: missing guarantee for {name}"));
        failures.AddRange(missing.Select(name => $"{Document}: unclassified operation {name}"));
        return failures;
    }
}
