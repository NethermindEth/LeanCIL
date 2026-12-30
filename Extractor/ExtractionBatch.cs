using System.Security.Cryptography;
using System.Text.Json;

namespace Nethermind.LeanCIL;

internal static partial class Program
{
    sealed record ExtractionRequest(string Assembly, string? Identity, string Entry, string Output, string Profile,
        string[]? InitializedTypes, string[]? TypeArguments = null, string[]? Imports = null,
        string[]? References = null);

    // Only immutable assembly and PDB bytes cross requests. Validation rewrites Cecil instruction operands,
    // and symbols attach readers to modules, so every request owns fresh modules and symbol readers.
    internal sealed class ExtractionBatch
    {
        internal sealed record AssemblySnapshot(byte[] Bytes, string Hash)
        {
            bool signaturesValidated;

            internal void ValidateSignatures()
            {
                if (signaturesValidated) return;
                PlatformSignatures.Validate(Bytes);
                signaturesValidated = true;
            }
        }
        readonly Dictionary<string, AssemblySnapshot> assemblies = new(StringComparer.Ordinal);
        readonly Dictionary<string, string?> files = new(StringComparer.Ordinal);
        readonly Dictionary<string, Symbols.PdbFile?> pdbFiles = new(StringComparer.Ordinal);
        readonly bool preloadSymbols;

        internal string ExtractorHash { get; }

        // Blocker reports load symbols separately so they can report even an unreadable PDB.
        internal ExtractionBatch(bool preloadSymbols = true)
        {
            this.preloadSymbols = preloadSymbols;
            var extractor = typeof(LeanEmitter).Assembly.Location;
            ExtractorHash = Hash(File.ReadAllBytes(extractor));
            files.Add(extractor, ExtractorHash);
        }

        static string Hash(byte[] bytes) => Convert.ToHexStringLower(SHA256.HashData(bytes));

        static string? FileHash(string path) => File.Exists(path) ? Hash(File.ReadAllBytes(path)) : null;

        internal void Track(string path)
        {
            path = Path.GetFullPath(path);
            if (!files.ContainsKey(path)) files.Add(path, FileHash(path));
        }

        internal AssemblySnapshot ReadAssembly(string path)
        {
            var image = ReadImage(path);
            if (preloadSymbols) ReadPdb(Path.ChangeExtension(path, ".pdb"));
            return image;
        }

        /// <summary>Immutable PE bytes shared by the batch and rechecked at completion.</summary>
        internal AssemblySnapshot ReadImage(string path)
        {
            path = Path.GetFullPath(path);
            if (assemblies.TryGetValue(path, out var snapshot)) return snapshot;
            var bytes = File.ReadAllBytes(path);
            snapshot = new(bytes, Hash(bytes));
            assemblies.Add(path, snapshot);
            files.TryAdd(path, snapshot.Hash);
            return snapshot;
        }

        /// <summary>The PDB at <paramref name="path"/>, read and hashed once per batch; null when there is none.
        /// </summary>
        internal Symbols.PdbFile? ReadPdb(string path)
        {
            path = Path.GetFullPath(path);
            if (pdbFiles.TryGetValue(path, out var pdb)) return pdb;
            pdb = Symbols.PdbFile.Load(path);
            pdbFiles.Add(path, pdb);
            files.TryAdd(path, pdb?.Sha256);
            return pdb;
        }

        internal void RequireUnchanged()
        {
            foreach (var (path, hash) in files)
                if (FileHash(path) != hash)
                    throw new InvalidDataException("Extraction batch input changed: " + CliPaths.Display(path));
        }
    }

    // A batch contains one extraction operation and cannot dispatch other CLI commands.
    static int RunExtractionBatch(string[] args)
    {
        if (args is not ["extract" or "check", _])
            throw new ArgumentException("Usage: generated-extraction-batch extract|check requests.json");
        var requests = JsonSerializer.Deserialize<ExtractionRequest[]>(File.ReadAllBytes(args[1]),
            new JsonSerializerOptions(JsonSerializerDefaults.Web))
            ?? throw new InvalidDataException("Missing extraction batch requests.");
        // Outputs in another case are distinct only where the volume is known to tell case apart; a link never is.
        var outputs = new HashSet<string>(global::Program.CollidingLocationComparer);
        foreach (var request in requests)
        {
            if (request is null || string.IsNullOrWhiteSpace(request.Assembly) ||
                string.IsNullOrWhiteSpace(request.Entry) || string.IsNullOrWhiteSpace(request.Output) ||
                string.IsNullOrWhiteSpace(request.Profile))
                throw new InvalidDataException("Incomplete extraction batch request.");
            // Only option/value pairs of the contract import options may reach `extract`.
            var imports = request.Imports ?? [];
            var options = imports.Where((_, index) => index % 2 == 0);
            if (imports.Length % 2 != 0 ||
                options.Any(option => !ImportOptions.Names(option) && !InterfaceAssumptions.Names(option)))
                throw new InvalidDataException("Extraction batch imports must be contract import option/value pairs.");
            // `check` replays the references its extraction recorded and takes none.
            if (args[0] == "check" && request.References is { Length: > 0 })
                throw new InvalidDataException("A check request replays its recorded references.");
            if (request.References?.Any(string.IsNullOrWhiteSpace) == true)
                throw new InvalidDataException("Extraction batch references require a DLL path.");
            if (!outputs.Add(global::Program.ResolvedPath(request.Output)))
                throw new InvalidDataException("Extraction batch outputs must be distinct.");
        }
        var batch = new ExtractionBatch();
        foreach (var request in requests)
        {
            if (request.Profile.StartsWith('@')) batch.Track(request.Profile[1..]);
            var result = Run([args[0], request.Assembly, request.Entry, request.Output, request.Profile,
                .. request.Identity is null ? Array.Empty<string>() : ["--assembly", request.Identity],
                .. (request.InitializedTypes ?? []).SelectMany(type => new[] { "--assume-initialized", type }),
                .. (request.TypeArguments ?? []).SelectMany(type => new[] { "--type-argument", type }),
                .. request.Imports ?? [],
                .. (request.References ?? []).SelectMany(path => new[] { "--reference", path })], batch);
            if (result != 0) return result;
        }
        batch.RequireUnchanged();
        return 0;
    }
}
