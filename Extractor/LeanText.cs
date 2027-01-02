using System.Globalization;
using System.Numerics;

namespace Nethermind.LeanCIL;

/// <summary>The spellings of Lean values that several renderers share.</summary>
internal static class LeanText
{
    /// <summary>A Lean `Bool` literal.</summary>
    internal static string Bool(bool value) => value ? "true" : "false";

    /// <summary>Lean reads a negative integer with an ASCII minus sign in every locale.</summary>
    internal static string Integer<T>(T value) where T : IBinaryInteger<T> =>
        value.ToString(null, CultureInfo.InvariantCulture);

    /// <summary>A word formed from an IL integer at its stack width.</summary>
    internal static string BitVecOfInt(int width, long value) =>
        string.Create(CultureInfo.InvariantCulture, $"BitVec.ofInt {width} ({value})");

    /// <summary>Raw layout sizes, including the negative sentinels for absent metadata.</summary>
    internal static string LayoutSize(int packing, int declaredSize) =>
        string.Create(CultureInfo.InvariantCulture, $"packing := {packing}, declaredSize := {declaredSize}");

    /// <summary>A method index written as its number, which a template replaces with a callee parameter.</summary>
    internal static string MethodNumber(int method) => $"{method}";

    /// <summary>The Lean list of the parenthesized class types a class derives from, nearest first.</summary>
    internal static string ClassList(IEnumerable<string> classes) =>
        "[" + string.Join(", ", classes.Select(type => $"({type})")) + "]";
}
