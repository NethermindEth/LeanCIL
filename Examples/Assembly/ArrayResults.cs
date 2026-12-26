using System;

namespace Examples;

public static class ArrayResults
{
    public static byte[] Empty() => Array.Empty<byte>();

    public static char[] EmptyCharacters() => [];

    public static int EmptyLength() => Array.Empty<long>().Length;

    public static byte[] Copy(Span<byte> source) => source.ToArray();

    public static byte[] ReadOnlyCopy(ReadOnlySpan<byte> source) => source.ToArray();

    public static char[] CopyCharacters(ReadOnlySpan<char> source) => source.ToArray();

    public static int[] CopyIntegers(Span<int> source) => source.ToArray();

    public static byte[] CopyMiddle(ReadOnlySpan<byte> source) => source.Slice(1, 4).ToArray();

    public static byte[] StackCopy(byte first)
    {
        Span<byte> buffer = stackalloc byte[4];
        buffer[0] = first;
        buffer[3] = 7;
        return buffer.ToArray();
    }

    public static int SourceAfterCopyWrite(Span<byte> source)
    {
        var copy = source.ToArray();
        copy[0] = 200;
        return source[0];
    }

    public static int CopyAfterSourceWrite(Span<byte> source)
    {
        var copy = source.ToArray();
        source[0] = 200;
        return copy[0];
    }

    public static string[] EmptyStrings() => Array.Empty<string>();

    public static Unsigned8[] EmptyEnums() => Array.Empty<Unsigned8>();

    public static Unsigned8[] CopyEnums(ReadOnlySpan<Unsigned8> source) => source.ToArray();
}
