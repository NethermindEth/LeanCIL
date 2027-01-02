using System.Reflection.PortableExecutable;
using System.Security.Cryptography;
using System.Text;
using System.Text.RegularExpressions;
using Mono.Cecil;
using Mono.Cecil.Cil;
using Mono.Collections.Generic;
using BlobContentId = System.Reflection.Metadata.BlobContentId;
using MetadataReader = System.Reflection.Metadata.MetadataReader;
using MetadataReaderProvider = System.Reflection.Metadata.MetadataReaderProvider;

namespace Nethermind.LeanCIL;

// Local names and source locations from a matching portable PDB. They only locate: nothing in
// Extracted.lean depends on them, and a missing or mismatched PDB leaves extraction unchanged.
internal static partial class Symbols
{
    /// <summary>A portable PDB's bytes and their SHA-256.</summary>
    internal sealed record PdbFile(byte[] Bytes, string Sha256)
    {
        /// <summary>The PDB at <paramref name="path"/>, or null when there is none.</summary>
        internal static PdbFile? Load(string path)
        {
            if (!File.Exists(path)) return null;
            var bytes = File.ReadAllBytes(path);
            return new(bytes, Convert.ToHexString(SHA256.HashData(bytes)).ToLowerInvariant());
        }
    }

    // A symbol reader works from memory. Opening the assembly or PDB may still fail with an I/O error.
    internal static bool Malformed(Exception error) => error is SymbolsNotMatchingException or
        BadImageFormatException or EndOfStreamException or InvalidDataException or ArgumentException or
        InvalidOperationException or OverflowException or IndexOutOfRangeException;

    internal sealed class ReadFailure(string message, MethodDefinition? method, Exception error)
        : IOException(message, error)
    {
        internal MethodDefinition? Method { get; } = method;
    }

    /// <summary>The PDB failure behind a contextual admission diagnostic, if any.</summary>
    internal static ReadFailure? Failure(Exception? error)
    {
        for (; error is not null; error = error.InnerException)
            if (error is ReadFailure failure) return failure;
        return null;
    }

    // Cecil attaches a matching PDB before reading each method's tables and sequence-point blobs.
    sealed class DiagnosticReader(ISymbolReader reader, ModuleDefinition module, string source) : ISymbolReader
    {
        public void Dispose() => reader.Dispose();
        public ISymbolWriterProvider GetWriterProvider() => reader.GetWriterProvider();
        internal Exception? HeaderError { get; private set; }

        public bool ProcessDebugHeader(ImageDebugHeader header)
        {
            try { return reader.ProcessDebugHeader(header); }
            catch (Exception error) when (Malformed(error))
            {
                // Returning false lets Cecil detach this reader before the caller disposes it.
                HeaderError = error;
                return false;
            }
        }

        ReadFailure Unreadable(Exception error, MethodDefinition? method)
        {
            var reason = error is ArgumentNullException { ParamName: "document" }
                ? "has an invalid document reference" : "contains invalid debug information";
            var detail = method is null ? "\n  The custom debug information is invalid." :
                $"\n  MethodDebugInformation row {method.MetadataToken.RID} {reason}.\n  Method: {method.FullName}";
            return CliDiagnostics.WithNext(new ReadFailure(
                $"Unreadable portable PDB {source} for module {module.Name}." + detail, method, error),
                "Rebuild the assembly and its portable PDB together, then retry.");
        }

        public Collection<CustomDebugInformation> Read(ICustomDebugInformationProvider owner)
        {
            try { return reader.Read(owner); }
            catch (Exception error) when (Malformed(error))
            {
                throw Unreadable(error, owner is MethodDebugInformation info ? info.Method : owner as MethodDefinition);
            }
        }

        public MethodDebugInformation Read(MethodDefinition method)
        {
            try { return reader.Read(method); }
            catch (Exception error) when (Malformed(error)) { throw Unreadable(error, method); }
        }
    }

    // Symbols.lean uses forward slashes for both separators. Blocker spans retain the recorded path.
    static string SymbolPath(string path) => path.Replace('\\', '/');

    /// <summary>Paths shared by multiple Document rows, including rows outside the extracted methods.</summary>
    internal static HashSet<string> AmbiguousPaths(MetadataReader reader, bool normalizeSeparators)
    {
        var paths = new HashSet<string>(StringComparer.Ordinal);
        var ambiguous = new HashSet<string>(StringComparer.Ordinal);
        foreach (var handle in reader.Documents)
        {
            var name = reader.GetString(reader.GetDocument(handle).Name);
            if (normalizeSeparators) name = SymbolPath(name);
            if (!paths.Add(name)) ambiguous.Add(name);
        }
        return ambiguous;
    }

    /// <summary>A matching portable PDB or the reason the image has no unambiguous source of symbols.</summary>
    internal sealed record Selection(string Status, string Source, MetadataReaderProvider? Provider = null,
        PdbFile? Adjacent = null, string? Reason = null) : IDisposable
    {
        public void Dispose() => Provider?.Dispose();

        /// <summary>Null when document paths are unreadable even if PDB locals are usable.</summary>
        internal IReadOnlySet<string>? AmbiguousSymbolPaths()
        {
            if (Provider is null) return null;
            try { return AmbiguousPaths(Provider.GetMetadataReader(), normalizeSeparators: true); }
            catch (Exception error) when (Malformed(error)) { return null; }
        }

        internal string? Attach(ModuleDefinition module, string assemblyPath, out string? notice)
        {
            string Skipped(string reason) => $"Symbols: not read from portable PDB {Source} ({reason})";
            notice = Reason is null ? null : Skipped(Reason);
            if (Provider is null) return null;
            DiagnosticReader? reader = null;
            try
            {
                var inner = Adjacent is null
                    ? new EmbeddedPortablePdbReaderProvider().GetSymbolReader(module, assemblyPath)
                    : new PortablePdbReaderProvider().GetSymbolReader(module,
                        new MemoryStream(Adjacent.Bytes, writable: false));
                reader = new(inner, module, Source);
                module.ReadSymbols(reader, true);
                reader = null; // The module owns the attached reader.
                return Adjacent?.Sha256 ?? "embedded";
            }
            catch (Exception error) when (Malformed(error))
            {
                notice = Skipped(reader?.HeaderError?.Message ?? error.Message);
                return null;
            }
            finally { reader?.Dispose(); }
        }
    }

    /// <summary>Match a portable PDB to the single CodeView identity of the given assembly image.</summary>
    internal static Selection Select(byte[]? assembly, string path, Func<string, PdbFile?> readPdb)
    {
        var source = CliPaths.Display(path);
        MetadataReaderProvider? provider = null;
        try
        {
            using var image = new PEReader(assembly is null ? File.OpenRead(path) :
                new MemoryStream(assembly, writable: false));
            var directory = image.ReadDebugDirectory();
            var embedded = directory.Where(entry => entry.Type == DebugDirectoryEntryType.EmbeddedPortablePdb)
                .ToArray();
            var views = directory.Where(entry => entry.Type == DebugDirectoryEntryType.CodeView).ToArray();
            if (embedded.Length != 0) source = "embedded in " + source;
            if (embedded.Length > 1 || views.Length > 1)
                return new("ambiguous", source, Reason: "ambiguous portable PDB debug directory");
            if (views is not [{ IsPortableCodeView: true }])
                return embedded.Length == 0 ? new("missing", source) :
                    new("unreadable", source, Reason: "no portable CodeView record for the embedded PDB");
            PdbFile? adjacent = null;
            if (embedded.Length == 1)
                provider = image.ReadEmbeddedPortablePdbDebugDirectoryData(embedded[0]);
            else
            {
                var pdb = Path.ChangeExtension(path, ".pdb");
                source = CliPaths.Display(pdb);
                if (readPdb(pdb) is not { } file) return new("missing", source);
                adjacent = file;
                provider = MetadataReaderProvider.FromPortablePdbStream(new MemoryStream(file.Bytes, writable: false));
            }
            var header = provider.GetMetadataReader().DebugMetadataHeader ?? throw new BadImageFormatException();
            var view = image.ReadCodeViewDebugDirectoryData(views[0]);
            var id = new BlobContentId(header.Id);
            if (view.Age != 1 || view.Guid != id.Guid || views[0].Stamp != id.Stamp)
                return new("stale", source, Reason: "portable PDB identity differs from the assembly");
            var selection = new Selection("matched", source, provider, adjacent);
            provider = null;
            return selection;
        }
        catch (Exception error) when (Malformed(error)) { return new("unreadable", source, Reason: error.Message); }
        finally { provider?.Dispose(); }
    }

    internal static string? Read(ModuleDefinition module, string assemblyPath, out string? notice,
        Func<string, PdbFile?>? pdbFile = null)
    {
        using var selection = Select(null, assemblyPath, pdbFile ?? PdbFile.Load);
        return selection.Attach(module, assemblyPath, out notice);
    }

    static Dictionary<int, int> Pcs(MethodDefinition definition) =>
        definition.Body.Instructions.Select((instruction, pc) => (instruction.Offset, pc)).ToDictionary(p => p.Offset, p => p.pc);

    static IEnumerable<SequencePoint> Points(MethodDefinition definition) =>
        definition.DebugInformation.HasSequencePoints ? definition.DebugInformation.SequencePoints.Where(p => !p.IsHidden) : [];

    // The nearest visible sequence point at or before an IL offset, as `file:line:column`.
    internal static string? Location(MethodDefinition method, int offset, Func<string, string> file)
    {
        var point = Points(MethodSpecialization.Definition(method)).LastOrDefault(p => p.Offset <= offset);
        return point is null ? null : $"{file(point.Document.Url)}:{point.StartLine}:{point.StartColumn}";
    }

    [GeneratedRegex(@"\bIL_([0-9a-f]{4,})\b")]
    private static partial Regex OffsetLabel { get; }

    internal static int? InstructionOffset(string message) => OffsetLabel.Match(message) is { Success: true } label
        ? Convert.ToInt32(label.Groups[1].Value, 16) : null;

    // `InMethod` appends this to instruction errors, whose messages carry Cecil's `IL_xxxx` label.
    internal static string? Locate(MethodDefinition method, string message) =>
        InstructionOffset(message) is int offset && Location(method, offset, Path.GetFileName) is { } at
            ? "\n  Source: " + at : null;

    internal static string Emit(MethodDefinition[] methods, string origin, IReadOnlySet<string>? ambiguousPaths,
        out IReadOnlySet<string>? ambiguousFiles)
    {
        var definitions = methods.Select(MethodSpecialization.Definition).ToArray();
        // Paths are relative to the documents' common directory, so output does not depend on the build machine.
        var documents = definitions.SelectMany(Points).Select(p => p.Document.Url).Distinct().ToArray();
        var directories = documents.Select(d => d.Split('/', '\\')[..^1]).ToArray();
        var shared = directories.Length == 0 ? 0 : Enumerable.Range(0, directories.Min(d => d.Length))
            .TakeWhile(i => directories.All(d => d[i] == directories[0][i])).Count();
        string Display(string url) => string.Join('/', url.Split('/', '\\').Skip(shared));
        // Diagnostic paths use the same shortening as the checked points. Keep proof inputs unchanged.
        ambiguousFiles = ambiguousPaths is { Count: > 0 }
            ? documents.Select(SymbolPath).Where(ambiguousPaths.Contains).Select(Display)
                .ToHashSet(StringComparer.Ordinal)
            : ambiguousPaths;

        var lean = new StringBuilder();
        lean.AppendLine($"-- Generated from the {(origin == "embedded" ? "embedded portable PDB" : "portable PDB with SHA-256 " + origin)}.");
        lean.AppendLine("-- Names and locations only choose indices for proofs and diagnostics; they are not proof evidence.");
        lean.AppendLine("namespace ExtractedSymbols");
        lean.AppendLine("/-- Per method in program order: `(slot, startPc, endPc, name)`, with `endPc` exclusive. -/");
        lean.AppendLine("def locals : List (List (Nat × Nat × Nat × String)) := [");
        lean.AppendLine(string.Join(",\n", definitions.Select(definition =>
        {
            var pcs = Pcs(definition);
            var count = definition.Body.Instructions.Count;
            var scoped = new List<string>();
            void Visit(ScopeDebugInformation scope)
            {
                if (pcs.TryGetValue(scope.Start.Offset, out var start))
                {
                    var end = scope.End.IsEndOfMethod ? count : pcs.GetValueOrDefault(scope.End.Offset, count);
                    foreach (var variable in scope.Variables.Where(v => !v.IsDebuggerHidden && !string.IsNullOrEmpty(v.Name)))
                        scoped.Add($"({variable.Index}, {start}, {end}, {IdentityText.Quote(variable.Name)})");
                }
                foreach (var inner in scope.Scopes) Visit(inner);
            }
            if (definition.DebugInformation.Scope is { } top) Visit(top);
            return "  [" + string.Join(", ", scoped) + "]";
        })) + "]");
        lean.AppendLine("/-- Per method in program order: `(pc, file, line, column)` for each visible sequence point. -/");
        lean.AppendLine("def points : List (List (Nat × String × Nat × Nat)) := [");
        lean.AppendLine(string.Join(",\n", definitions.Select(definition =>
        {
            var pcs = Pcs(definition);
            return "  [" + string.Join(", ", Points(definition).Where(p => pcs.ContainsKey(p.Offset))
                .Select(p =>
                {
                    var path = IdentityText.Quote(Display(p.Document.Url));
                    return $"({pcs[p.Offset]}, {path}, {p.StartLine}, {p.StartColumn})";
                })) + "]";
        })) + "]");
        lean.AppendLine("end ExtractedSymbols");
        return lean.ToString();
    }
}
