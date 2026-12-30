using System.Reflection.Metadata.Ecma335;
using System.Reflection.PortableExecutable;
using Mono.Cecil;
using Mono.Cecil.Cil;

internal static class ImportUseFixtures
{
    // Cecil interns equal references. Copy the first row after writing to keep the call tokens distinct.
    internal static void DuplicateCallRow(string assembly, string owner, string method)
    {
        MetadataToken[] tokens;
        using (var module = ModuleDefinition.ReadModule(assembly))
        {
            var entry = module.GetType(owner).Methods.Single(candidate => candidate.Name == method);
            tokens = entry.Body.Instructions.Where(site => site.OpCode == OpCodes.Call)
                .Select(site => ((MethodReference)site.Operand).MetadataToken).ToArray();
        }
        if (tokens.Length != 2 || tokens[0].TokenType != tokens[1].TokenType || tokens[0].RID == tokens[1].RID)
            throw new InvalidOperationException("Expected two distinct call tokens in the same table.");
        var table = tokens[0].TokenType switch
        {
            TokenType.MemberRef => TableIndex.MemberRef,
            TokenType.MethodSpec => TableIndex.MethodSpec,
            _ => throw new InvalidOperationException("Expected a MemberRef or MethodSpec.")
        };
        var image = File.ReadAllBytes(assembly);
        using var pe = new PEReader(new MemoryStream(image));
        var reader = System.Reflection.Metadata.PEReaderExtensions.GetMetadataReader(pe);
        var start = pe.PEHeaders.MetadataStartOffset + reader.GetTableMetadataOffset(table);
        var width = reader.GetTableRowSize(table);
        Span<byte> Row(MetadataToken token) => image.AsSpan(start + ((int)token.RID - 1) * width, width);
        Row(tokens[0]).CopyTo(Row(tokens[1]));
        File.WriteAllBytes(assembly, image);
    }
}
