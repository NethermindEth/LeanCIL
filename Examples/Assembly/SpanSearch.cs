using System;

namespace Examples;

public static class SpanSearch
{
    public static int ReadOnlyIndex(ReadOnlySpan<byte> source, byte value) => source.IndexOfAnyExcept(value);

    public static int WritableIndex(Span<byte> source, byte value) => source.IndexOfAnyExcept(value);

    public static bool PrefixNonZero(ReadOnlySpan<byte> source) => source.Slice(0, 4).IndexOfAnyExcept((byte)0) >= 0;

    public static int SignedIndex(ReadOnlySpan<sbyte> source, sbyte value) => source.IndexOfAnyExcept(value);

    public static int CharIndex(ReadOnlySpan<char> source, char value) => source.IndexOfAnyExcept(value);

    public static int WritableCharIndex(Span<char> source, char value) => source.IndexOfAnyExcept(value);

    public static int Int32Index(ReadOnlySpan<int> source, int value) => source.IndexOfAnyExcept(value);

    public static int UInt64Index(ReadOnlySpan<ulong> source, ulong value) => source.IndexOfAnyExcept(value);
}
