using System.Text;

namespace Nethermind.LeanCIL;

/// <summary>Byte lists as the extractor writes them into Lean.</summary>
internal static class ByteLiterals
{
    internal static string Utf8(string text) => Of(Encoding.UTF8.GetBytes(text));

    /// <summary>
    /// A <c>CIL.Extraction.fixedBytes</c> literal holds the length and the big-endian code written by
    /// <see cref="NumeralCode.Append(StringBuilder, ReadOnlySpan{byte})"/>. The elaborator reads these numerals
    /// without building a list constructor for every byte.
    /// </summary>
    internal static string Of(byte[] data)
    {
        if (data.Length == 0) return "[]";
        var text = new StringBuilder($"(CIL.Extraction.fixedBytes {data.Length} ");
        NumeralCode.Append(text, data);
        return text.Append(')').ToString();
    }
}
