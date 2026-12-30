using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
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

    sealed record Pdb(string AssemblySha256, Symbols.Selection Selection)
    {
        internal HashSet<string>? AmbiguousPaths { get; set; }
        internal Exception? Failure { get; init; }
    }

    readonly Dictionary<ModuleDefinition, Pdb> modules = [];

    public void Dispose()
    {
        foreach (var symbols in modules.Values) symbols.Selection.Dispose();
    }

    /// <summary>Only the selected module gets Cecil symbols. Reference PDBs are for navigation alone.</summary>
    internal (string? Origin, Exception? Failure) ReadForExtraction(ModuleDefinition module, string path)
    {
        var pdb = modules[module];
        if (pdb.Failure is not null) return (null, pdb.Failure);
        Exception? failure = null;
        try
        {
            var origin = pdb.Selection.Attach(module, path, out _);
            if (origin is not null || pdb.Selection.Provider is null) return (origin, null);
        }
        catch (Exception error) when (Unreadable(error)) { failure = error; }
        pdb.Selection.Dispose();
        modules[module] = new(pdb.AssemblySha256, new("unreadable", path));
        return (null, failure);
    }

    internal void Add(ModuleDefinition module, string path, Program.ExtractionBatch batch)
    {
        var image = batch.ReadImage(path);
        try { modules.Add(module, new(image.Hash, Symbols.Select(image.Bytes, path, batch.ReadPdb))); }
        catch (Exception error) when (Unreadable(error))
        {
            modules.Add(module, new(image.Hash, new("unreadable", path)) { Failure = error });
        }
    }

    static bool Unreadable(Exception error) =>
        Symbols.Malformed(error) || error is IOException or UnauthorizedAccessException;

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

    static (string Status, SourceSpan? Span) Locate(Pdb? pdb, Blockers.Site site)
    {
        // Validation can reject the method itself for lying outside the pinned assemblies.
        if (pdb is null) return ("unpinned", null);
        if (pdb.Selection.Provider is not { } provider) return (pdb.Selection.Status, null);
        if (site.UnreadableSymbols) return ("unreadable", null);
        try
        {
            var reader = provider.GetMetadataReader();
            var method = (MethodDefinitionHandle)MetadataTokens.Handle(site.MethodToken);
            var information = reader.GetMethodDebugInformation(method);
            if (MetadataTokens.GetRowNumber(information.Document) > reader.Documents.Count)
                return ("unreadable", null);
            SequencePoint? selected = null;
            foreach (var point in information.GetSequencePoints())
            {
                if (point.Document.IsNil || MetadataTokens.GetRowNumber(point.Document) > reader.Documents.Count)
                    return ("unreadable", null);
                if (!point.IsHidden && point.Offset <= site.IlOffset) selected = point;
            }
            if (site.IlOffset is null) return ("noInstruction", null);
            if (selected is not { } at) return ("noVisiblePoint", null);
            var document = reader.GetDocument(at.Document);
            var path = reader.GetString(document.Name);
            pdb.AmbiguousPaths ??= AmbiguousPaths(reader);
            if (pdb.AmbiguousPaths.Contains(path)) return ("ambiguous", null);
            if (string.IsNullOrWhiteSpace(path) || at.StartLine < 1 || at.StartColumn < 1 ||
                at.EndLine < at.StartLine || at.EndColumn < 1 ||
                at.EndLine == at.StartLine && at.EndColumn < at.StartColumn)
                return ("unreadable", null);
            var id = Convert.ToHexStringLower(reader.DebugMetadataHeader!.Id.AsSpan());
            return ("matched", new(id, MetadataTokens.GetRowNumber(at.Document), path,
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
