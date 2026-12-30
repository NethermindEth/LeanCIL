using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using System.Reflection.PortableExecutable;

// Each fixture changes only debug data. The method rows, method bodies and original PDB identifier stay intact.
internal static class BlockerPdb
{
    internal static byte[] InvalidMethodRow(byte[] symbols, int token, bool invalidBlob = false)
    {
        var damaged = symbols.ToArray();
        using var provider = MetadataReaderProvider.FromPortablePdbStream(new MemoryStream(symbols));
        var reader = provider.GetMetadataReader();
        var row = MetadataTokens.GetRowNumber((MethodDefinitionHandle)MetadataTokens.Handle(token));
        const TableIndex table = TableIndex.MethodDebugInformation;
        if (reader.GetTableRowSize(table) != 4)
            throw new InvalidOperationException("Expected two small indices in the fixture PDB.");
        int start = reader.GetTableMetadataOffset(table) + (row - 1) * reader.GetTableRowSize(table);
        if (invalidBlob) damaged[start + 2] = damaged[start + 3] = byte.MaxValue;
        else damaged[start] = checked((byte)(reader.Documents.Count + 1));
        return damaged;
    }

    // A method with two mapped documents has a nil Document column and a document change inside the blob.
    internal static byte[] InvalidLastDocument(byte[] symbols, int token)
    {
        var damaged = symbols.ToArray();
        using var provider = MetadataReaderProvider.FromPortablePdbStream(new MemoryStream(symbols));
        var reader = provider.GetMetadataReader();
        var method = reader.GetMethodDebugInformation((MethodDefinitionHandle)MetadataTokens.Handle(token));
        var document = MetadataTokens.GetRowNumber(method.GetSequencePoints().Last().Document);
        var blob = reader.GetBlobBytes(method.SequencePointsBlob);
        var change = blob.AsSpan().LastIndexOf(new byte[] { 0, checked((byte)document) });
        var start = reader.GetHeapMetadataOffset(HeapIndex.Blob) +
            MetadataTokens.GetHeapOffset(method.SequencePointsBlob);
        if (!method.Document.IsNil || change <= 0 || blob.Length >= 128 || symbols[start] != blob.Length)
            throw new InvalidOperationException("Expected a short sequence-point blob with a document change.");
        // Skip the blob length byte and the zero marker that introduces a document change.
        damaged[start + 1 + change + 1] = checked((byte)(reader.Documents.Count + 1));
        return damaged;
    }

    internal static IEnumerable<(string Name, string Status, byte[] Image)> DirectoryCases(string path, bool embedded)
    {
        var bytes = File.ReadAllBytes(path);
        using var image = new PEReader(new MemoryStream(bytes));
        var directory = image.ReadDebugDirectory();
        if (!image.PEHeaders.TryGetDirectoryOffset(image.PEHeaders.PEHeader!.DebugTableDirectory, out var start))
            throw new InvalidOperationException("Missing debug directory.");
        const int entrySize = 28;
        const int stampOffset = 4;
        const int minorVersionOffset = 10;
        const int typeOffset = 12;
        int Entry(DebugDirectoryEntry entry) => start + directory.IndexOf(entry) * entrySize;
        var codeView = Entry(directory.Single(entry => entry.IsPortableCodeView));
        var checksum = Entry(directory.Single(entry => entry.Type == DebugDirectoryEntryType.PdbChecksum));
        var duplicate = bytes.ToArray();
        Array.Copy(bytes, codeView, duplicate, checksum, entrySize);
        yield return ("Duplicate", "ambiguous", duplicate);
        // A nonportable CodeView competes with the portable record even when both name the same file.
        var mixed = duplicate.ToArray();
        mixed.AsSpan(checksum + minorVersionOffset, sizeof(ushort)).Clear();
        yield return ("Mixed", "ambiguous", mixed);
        var stale = bytes.ToArray();
        stale[codeView + stampOffset] ^= 1;
        yield return ("Stamp", "stale", stale);
        if (!embedded) yield break;
        var nonportable = bytes.ToArray();
        nonportable.AsSpan(codeView + minorVersionOffset, sizeof(ushort)).Clear();
        yield return ("Nonportable", "unreadable", nonportable);
        var missing = nonportable.ToArray();
        missing.AsSpan(codeView + typeOffset, sizeof(uint)).Clear();
        yield return ("Missing", "unreadable", missing);
        var pdb = directory.Single(entry => entry.Type == DebugDirectoryEntryType.EmbeddedPortablePdb);
        const int embeddedHeaderSize = 8;
        bytes[pdb.DataPointer + embeddedHeaderSize] = byte.MaxValue;
        yield return ("Deflate", "unreadable", bytes);
    }
}
