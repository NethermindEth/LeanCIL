using System.Collections.Immutable;
using System.Reflection.PortableExecutable;
using System.Security.Cryptography;
using System.Text.Json;
using Mono.Cecil;

namespace Nethermind.LeanCIL;

internal static partial class Program
{
    sealed record ExtractionRequest(string Assembly, string? Identity, string Entry, string Output, string Profile,
        string[]? InitializedTypes, string[]? TypeArguments = null, string[]? Imports = null,
        string[]? References = null);

    // Assembly and PDB bytes and platform modules cross requests. Consecutive requests on one assembly and one
    // reference list also share its pinned modules, whose rewritten operands are restored after each request.
    internal sealed class ExtractionBatch : IDisposable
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

        /// <summary>A trusted platform assembly, whose method bodies no extraction rewrites.</summary>
        internal sealed record PlatformImage(ModuleDefinition Module, MemoryStream Stream, PEReader Reader,
            MetadataImage Metadata) : IDisposable
        {
            public void Dispose()
            {
                Module.Dispose();
                Stream.Dispose();
                Reader.Dispose();
            }
        }

        // A shared module outlives the pins that first read it, so its references resolve in the active ones.
        sealed class ActivePins : IAssemblyResolver
        {
            static PinnedAssemblies Pins => PinnedAssemblies.Active ??
                throw new InvalidOperationException("A platform reference resolves only during an extraction.");

            public AssemblyDefinition Resolve(AssemblyNameReference name) => Pins.Resolve(name);

            public AssemblyDefinition Resolve(AssemblyNameReference name, ReaderParameters parameters) =>
                Pins.Resolve(name, parameters);

            public void Dispose() { }
        }

        readonly Dictionary<string, PlatformImage> platforms = new(StringComparer.Ordinal);
        readonly Dictionary<string, AssemblySnapshot> assemblies = new(StringComparer.Ordinal);
        readonly Dictionary<string, string?> files = new(StringComparer.Ordinal);
        readonly Dictionary<string, Symbols.PdbFile?> pdbFiles = new(StringComparer.Ordinal);
        readonly bool preloadSymbols;
        // Inputs no request holds; a request on another assembly releases them.
        PinnedInputs? idle;

        internal string ExtractorHash { get; }

        /// <summary>The runtime's trusted platform assemblies by simple name, listed once per batch.</summary>
        internal IReadOnlyDictionary<MetadataName, string> PlatformPaths { get; } =
            PinnedAssemblies.TrustedPlatformPaths();

        // Blocker reports load symbols separately so they can report even an unreadable PDB.
        internal ExtractionBatch(bool preloadSymbols = true)
        {
            this.preloadSymbols = preloadSymbols;
            var extractor = typeof(LeanEmitter).Assembly.Location;
            ExtractorHash = global::Program.Sha(extractor);
            files.Add(extractor, ExtractorHash);
        }

        static string Hash(byte[] bytes) => Convert.ToHexStringLower(SHA256.HashData(bytes));

        static string? FileHash(string path) => File.Exists(path) ? global::Program.Sha(path) : null;

        internal void Track(string path)
        {
            path = Path.GetFullPath(path);
            if (!files.ContainsKey(path)) files.Add(path, FileHash(path));
        }

        /// <summary>Whether no file is at `path`. A file that appears there later rejects the whole batch.</summary>
        internal bool IsAbsent(string path)
        {
            if (files.TryGetValue(path, out var hash)) return hash is null;
            if (File.Exists(path)) return false;
            files.Add(path, null);
            return true;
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

        /// <summary>The platform assembly at <paramref name="path"/>, whose module every request shares.</summary>
        internal PlatformImage ReadPlatform(string path)
        {
            if (platforms.TryGetValue(path, out var platform)) return platform;
            byte[] bytes = ReadImage(path).Bytes;
            PEReader reader = new(ImmutableArray.Create(bytes));
            try
            {
                MetadataImage metadata = new(reader);
                MemoryStream? stream = null;
                var module = StaticData.ReadModule(bytes, new ActivePins(), retained => stream = retained);
                platforms.Add(path, platform = new(module, stream!, reader, metadata));
                return platform;
            }
            catch { reader.Dispose(); throw; }
        }

        /// <summary>The pinned inputs of one request, which returns them by disposing them.</summary>
        internal PinnedInputs Pin(string assemblyPath, AssemblySnapshot image,
            IReadOnlyList<PinnedAssemblies.Source> references)
        {
            var kept = idle;
            idle = null;
            if (kept?.Serves(assemblyPath, image.Hash, references) == true)
            {
                kept.Pins.Activate();
                return kept;
            }
            kept?.Pins.Dispose();
            return new(assemblyPath, image, references, this);
        }

        internal void Keep(PinnedInputs inputs)
        {
            idle?.Pins.Dispose();
            idle = inputs;
        }

        public void Dispose()
        {
            idle?.Pins.Dispose();
            idle = null;
            foreach (var platform in platforms.Values) platform.Dispose();
            platforms.Clear();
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
        if (args is not (["extract" or "check", _] or ["extract", _, _]))
            throw new ArgumentException("Usage: generated-extraction-batch extract|check requests.json\n" +
                "       generated-extraction-batch extract requests.json rejections.json");
        var requests = JsonSerializer.Deserialize<ExtractionRequest[]>(File.ReadAllBytes(args[1]),
            new JsonSerializerOptions(JsonSerializerDefaults.Web))
            ?? throw new InvalidDataException("Missing extraction batch requests.");
        // Whatever stops this batch, a caller must not read the rejections of an earlier one.
        if (args.Length == 3) File.Delete(args[2]);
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
        // Given a rejections file, the batch also runs the requests after a rejected one.
        var rejections = args.Length == 3 ? new global::Program.ExtractionRejection?[requests.Length] : null;
        using var batch = new ExtractionBatch();
        for (var index = 0; index < requests.Length; index++)
        {
            var request = requests[index];
            if (request.Profile.StartsWith('@')) batch.Track(request.Profile[1..]);
            string[] command = [args[0], request.Assembly, request.Entry, request.Output, request.Profile,
                .. request.Identity is null ? Array.Empty<string>() : ["--assembly", request.Identity],
                .. (request.InitializedTypes ?? []).SelectMany(type => new[] { "--assume-initialized", type }),
                .. (request.TypeArguments ?? []).SelectMany(type => new[] { "--type-argument", type }),
                .. request.Imports ?? [],
                .. (request.References ?? []).SelectMany(path => new[] { "--reference", path })];
            if (rejections is not null) rejections[index] = Rejection(command, batch);
            else if (Run(command, batch) is not 0 and var code) return code;
        }
        batch.RequireUnchanged();
        if (rejections?.Any(rejection => rejection is not null) != true) return 0;
        File.WriteAllBytes(args[2], JsonSerializer.SerializeToUtf8Bytes(rejections));
        return 1;
    }

    /// <summary>The diagnostic of a rejected command, which is also written to stderr; null if it succeeded.</summary>
    static global::Program.ExtractionRejection? Rejection(string[] command, ExtractionBatch batch)
    {
        var errors = Console.Error;
        using var diagnostic = new StringWriter();
        Console.SetError(diagnostic);
        int code;
        bool unsupported = false;
        try
        {
            code = Run(command, batch, rejected: (stage, error) =>
                unsupported = stage == "metadata and CIL validation" &&
                    error is InvalidDataException or NotSupportedException &&
                    Rejections.Of(error) != Nethermind.LeanCIL.Rejection.Selector);
        }
        finally { Console.SetError(errors); }
        var message = diagnostic.ToString();
        errors.Write(message);
        return code == 0 ? null : new(message, unsupported ? ["leancil", .. command] : null);
    }
}
