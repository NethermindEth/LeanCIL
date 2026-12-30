using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using System.Reflection.PortableExecutable;
using ModuleDefinition = Mono.Cecil.ModuleDefinition;

namespace Nethermind.LeanCIL;

/// <summary>Advisory source locations for blocker sites in the selected and referenced modules.</summary>
internal sealed class BlockerSymbols : IDisposable
{
    sealed record SourceSpan(string pdbId, int documentId, string path, Guid? checksumAlgorithm, string? checksum,
        int ilOffset, int startLine, int startColumn, int endLine, int endColumn)
    {
        internal string Display => $"{path[(path.LastIndexOfAny(['/', '\\']) + 1)..]}:{startLine}:{startColumn}";
    }

    sealed record Documents(MetadataReaderProvider Provider, string Id, HashSet<string> AmbiguousPaths);

    sealed record Pdb(string AssemblySha256, string Status, string Description = "none",
        Documents? Documents = null);

    readonly Dictionary<ModuleDefinition, Pdb> modules = [];

    public void Dispose()
    {
        foreach (var symbols in modules.Values) symbols.Documents?.Provider.Dispose();
    }

    internal string Description(ModuleDefinition module) => modules[module].Description;

    /// <summary>A failure opening the selected module's extraction symbols precludes confirming admission.</summary>
    internal (string? Origin, Exception? Failure) ReadForExtraction(ModuleDefinition module, string path,
        Program.ExtractionBatch batch)
    {
        try { return (Symbols.Read(module, path, out _, batch.ReadPdb), null); }
        catch (Exception error) when (Unreadable(error))
        {
            var symbols = modules[module];
            symbols.Documents?.Provider.Dispose();
            modules[module] = new(symbols.AssemblySha256, "unreadable");
            return (null, error);
        }
    }

    // Only the selected module receives extraction symbols. Reference symbols are for navigation alone.
    internal void Add(ModuleDefinition module, string path, Program.ExtractionBatch batch)
    {
        var assembly = batch.ReadImage(path);
        modules.Add(module, Read(assembly, path, batch));
    }

    static bool Unreadable(Exception error) => error is BadImageFormatException or IOException or
        UnauthorizedAccessException or InvalidDataException or ArgumentException or InvalidOperationException or
        OverflowException or IndexOutOfRangeException;

    static HashSet<string> AmbiguousPaths(MetadataReader reader)
    {
        var paths = new HashSet<string>(StringComparer.Ordinal);
        var ambiguous = new HashSet<string>(StringComparer.Ordinal);
        foreach (var handle in reader.Documents)
        {
            var name = reader.GetString(reader.GetDocument(handle).Name);
            if (!paths.Add(name)) ambiguous.Add(name);
        }
        return ambiguous;
    }

    static Pdb Read(Program.ExtractionBatch.AssemblySnapshot assembly, string path, Program.ExtractionBatch batch)
    {
        MetadataReaderProvider? provider = null;
        try
        {
            using var image = new PEReader(new MemoryStream(assembly.Bytes, writable: false));
            var directory = image.ReadDebugDirectory();
            var embedded = directory.Where(entry => entry.Type == DebugDirectoryEntryType.EmbeddedPortablePdb)
                .ToArray();
            var views = directory.Where(entry => entry.IsPortableCodeView).ToArray();
            if (embedded.Length > 1 || views.Length > 1) return new(assembly.Hash, "ambiguous");
            string description;
            if (embedded.Length == 1)
            {
                provider = image.ReadEmbeddedPortablePdbDebugDirectoryData(embedded[0]);
                description = "embedded portable PDB";
            }
            else
            {
                if (views.Length == 0 || batch.ReadPdb(Path.ChangeExtension(path, ".pdb")) is not { } file)
                    return new(assembly.Hash, "missing");
                provider = MetadataReaderProvider.FromPortablePdbStream(new MemoryStream(file.Bytes, writable: false));
                description = "portable PDB " + file.Sha256;
            }
            var reader = provider.GetMetadataReader();
            var header = reader.DebugMetadataHeader ?? throw new BadImageFormatException();
            if (views.Length == 1)
            {
                var view = image.ReadCodeViewDebugDirectoryData(views[0]);
                var id = new BlobContentId(header.Id);
                if (view.Age != 1 || view.Guid != id.Guid || views[0].Stamp != id.Stamp)
                    return new(assembly.Hash, "stale");
            }
            var documents = new Documents(provider, Convert.ToHexStringLower(header.Id.AsSpan()),
                AmbiguousPaths(reader));
            provider = null;
            return new(assembly.Hash, "matched", description, documents);
        }
        catch (Exception error) when (Unreadable(error)) { return new(assembly.Hash, "unreadable"); }
        finally { provider?.Dispose(); }
    }

    static (string Status, SourceSpan? Span) Locate(Pdb? pdb, Blockers.Site site)
    {
        // Validation can reject the method itself for lying outside the pinned assemblies.
        if (pdb is null) return ("unpinned", null);
        if (pdb.Documents is not { } documents) return (pdb.Status, null);
        try
        {
            var reader = documents.Provider.GetMetadataReader();
            var method = (MethodDefinitionHandle)MetadataTokens.Handle(site.MethodToken);
            var information = reader.GetMethodDebugInformation(method);
            if (MetadataTokens.GetRowNumber(information.Document) > reader.Documents.Count)
                return ("unreadable", null);
            if (site.IlOffset is not int offset) return ("noInstruction", null);
            SequencePoint? selected = null;
            foreach (var point in information.GetSequencePoints())
            {
                if (point.Offset > offset) break;
                if (!point.IsHidden) selected = point;
            }
            if (selected is not { } at) return ("noVisiblePoint", null);
            var document = reader.GetDocument(at.Document);
            var path = reader.GetString(document.Name);
            if (documents.AmbiguousPaths.Contains(path)) return ("ambiguous", null);
            if (string.IsNullOrWhiteSpace(path) || at.StartLine < 1 || at.StartColumn < 1 ||
                at.EndLine < at.StartLine || at.EndColumn < 1 ||
                at.EndLine == at.StartLine && at.EndColumn < at.StartColumn)
                return ("unreadable", null);
            return (pdb.Status, new(documents.Id, MetadataTokens.GetRowNumber(at.Document), path,
                document.HashAlgorithm.IsNil ? null : reader.GetGuid(document.HashAlgorithm),
                document.Hash.IsNil ? null : Convert.ToHexStringLower(reader.GetBlobBytes(document.Hash)),
                at.Offset, at.StartLine, at.StartColumn, at.EndLine, at.EndColumn));
        }
        catch (Exception error) when (Unreadable(error)) { return ("unreadable", null); }
    }

    internal string? Display(Blockers.Site site) => Locate(modules.GetValueOrDefault(site.Module), site).Span?.Display;

    internal object Report(Blockers.Site site)
    {
        var pdb = modules.GetValueOrDefault(site.Module);
        var (status, span) = Locate(pdb, site);
        return new
        {
            method = site.Method, ilOffset = site.IlOffset, instruction = site.Instruction,
            source = span?.Display, message = site.Message,
            assemblyIdentity = site.Module.Assembly?.Name.FullName, mvid = site.Module.Mvid,
            assemblySha256 = pdb?.AssemblySha256, methodToken = site.MethodToken,
            symbolStatus = status, sourceSpan = span
        };
    }
}
