using System.Security.Cryptography;
using System.Text.Json;
using System.Text.Json.Nodes;
using Extractor = Nethermind.LeanCIL.Program;
using FeatureProfile = Nethermind.LeanCIL.FeatureProfile;

partial class Program
{
    /// <summary>Inputs independent of proof files. The assembly and symbols may change together on a build.</summary>
    sealed record WatchBinding(string Options, string Assembly, string? Symbols);

    /// <summary>A changed input invalidates this cycle even if the writer restores the original bytes.</summary>
    sealed class WatchInputsChanged : Exception { }

    /// <summary>
    /// A live watcher retains at most one immutable extraction per selection. A changed image can preserve
    /// a previous result for an unchanged leaf, but only an exact match supplies a new verification.
    /// </summary>
    sealed class WatchPreparations
    {
        const int MaxBytes = 32 * 1024 * 1024;
        sealed record Entry(WatchBinding Binding, string? Leaf, EditorExtraction Extraction, long Size);
        readonly Dictionary<string, Entry> entries = new(StringComparer.Ordinal);
        long bytes;

        internal void Clear()
        {
            entries.Clear();
            bytes = 0;
        }

        void Forget(string key)
        {
            if (entries.Remove(key, out var entry)) bytes -= entry.Size;
        }

        internal void Prune(IEnumerable<string> selections)
        {
            foreach (var key in entries.Keys.Except(selections).ToArray()) Forget(key);
        }

        static WatchBinding? Binding(string root, EditorSelection selection, SortedDictionary<string, string> inputs)
        {
            var assembly = selection.AssemblyPath;
            var directory = Path.GetDirectoryName(assembly);
            // Workspace has no explicit imports or references. A discovered contract can bind a second image.
            if (inputs.Keys.Any(path => path.EndsWith(".leancil.contracts", StringComparison.OrdinalIgnoreCase) &&
                LocationComparer.Equals(Path.GetDirectoryName(path), directory))) return null;
            var profile = selection.ProfilePath is { } path ? inputs.GetValueOrDefault(path) : "";
            var symbols = inputs.GetValueOrDefault(Path.ChangeExtension(assembly, ".pdb"));
            var tool = inputs.GetValueOrDefault(ExtractorPath);
            if (!inputs.TryGetValue(assembly, out var image) || image == UnavailableInput ||
                symbols == UnavailableInput || profile is null or UnavailableInput || tool is null or UnavailableInput)
                return null;
            var options = ContentKey(JsonSerializer.Serialize(new
            {
                selection = selection with { Proofs = [] }, profile, tool,
                toolchain = inputs.GetValueOrDefault(Path.Combine(root, "lean-toolchain"))
            }));
            return new(options, image, symbols);
        }

        static void CheckWatchInputs(EditorSelection selection, SortedDictionary<string, string> inputs,
            Extractor.ExtractionBatch batch, EditorExtraction extraction)
        {
            var assembly = selection.AssemblyPath;
            var symbols = Path.ChangeExtension(assembly, ".pdb");
            if (batch.ReadAssembly(assembly).Hash != inputs.GetValueOrDefault(assembly) ||
                batch.ExtractorHash != inputs.GetValueOrDefault(ExtractorPath) ||
                batch.ReadPdb(symbols)?.Sha256 != inputs.GetValueOrDefault(symbols))
                throw new WatchInputsChanged();
            try
            {
                batch.RequireUnchanged();
                if (selection.ProfilePath is not { } path) return;
                var bytes = File.ReadAllBytes(path);
                using var reader = new StreamReader(new MemoryStream(bytes));
                if (Convert.ToHexStringLower(SHA256.HashData(bytes)) != inputs.GetValueOrDefault(path) ||
                    FeatureProfile.FromJson(path, reader.ReadToEnd()) !=
                        extraction.Identity.GetProperty("profile").Deserialize<FeatureProfile>())
                    throw new WatchInputsChanged();
            }
            catch (Exception error) when (error is InvalidDataException or IOException or UnauthorizedAccessException)
            {
                throw new WatchInputsChanged();
            }
        }

        internal EditorExtraction Prepare(WatchSettings settings, string key, EditorSelection selection,
            SortedDictionary<string, string> inputs, WatchProof[] proofs, out bool reused)
        {
            reused = false;
            var binding = settings.Once ? null : Binding(settings.Root, selection, inputs);
            entries.TryGetValue(key, out var previous);
            if (binding is not null && previous?.Binding == binding)
            {
                reused = true;
                return previous.Extraction;
            }
            Forget(key);
            using var batch = new Extractor.ExtractionBatch();
            if (selection.ProfilePath is { } profile) batch.Track(profile);
            var leaf = binding is not null && selection.Profile == "scalar" &&
                selection.InitializedTypes.Length == 0 && selection.AssemblyIdentity is null
                ? Extractor.WatchLeafKey(selection.Assembly, selection.Method, batch) : null;
            if (leaf is not null && previous?.Leaf == leaf && previous.Binding.Options == binding!.Options &&
                proofs.All(item => item.Previous?.Extracted == previous.Extraction.SourceHash &&
                    item.Previous.Symbols == previous.Extraction.SymbolsHash))
            {
                CheckWatchInputs(selection, inputs, batch, previous.Extraction);
                // Keep the old image digest. A subsequent proof edit needs an extraction of the new image.
                entries.Add(key, previous);
                bytes += previous.Size;
                reused = true;
                return previous.Extraction;
            }
            var extraction = ExtractEditorSelection(selection, batch);
            if (SelectionModules.Key(extraction.Identity) != key)
                throw new InvalidDataException("The selection now extracts as another method.");
            CheckWatchInputs(selection, inputs, batch, extraction);
            if (extraction.Identity.GetProperty("assemblySha256").GetString() !=
                inputs.GetValueOrDefault(selection.AssemblyPath))
                throw new WatchInputsChanged();
            if (binding is null) return extraction;
            var size = 2L * (extraction.Source.Length + (long)extraction.Identity.GetRawText().Length +
                (extraction.Symbols?.Length ?? 0) + (extraction.Names?.Length ?? 0));
            if (size + bytes <= MaxBytes)
            {
                entries.Add(key, new(binding, leaf, extraction, size));
                bytes += size;
            }
            return extraction;
        }
    }

    /// <summary>
    /// Stages a private copy for the ordinary verifier. The manifest has exactly one relative file input.
    /// Neither the editable modules nor a previous proof directory supply any of these bytes.
    /// </summary>
    static string StageWatchExtraction(string directory, EditorExtraction extraction)
    {
        Directory.CreateDirectory(directory);
        foreach (var name in new[] { "identity.json", "Extracted.lean", "Symbols.lean", "verification.json" })
            File.Delete(Path.Combine(directory, name));
        var manifest = JsonObject.Create(extraction.Identity)!;
        manifest["assemblyPath"] = Path.GetRelativePath(directory, extraction.Assembly).Replace('\\', '/');
        var identity = JsonSerializer.Serialize(manifest, Json);
        File.WriteAllText(Path.Combine(directory, "identity.json"), identity);
        File.WriteAllText(Path.Combine(directory, "Extracted.lean"), extraction.Source);
        if (extraction.Symbols is { } symbols) File.WriteAllText(Path.Combine(directory, "Symbols.lean"), symbols);
        return ContentKey(identity);
    }
}
