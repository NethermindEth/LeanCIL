using System;

namespace Examples;

public static class SpanSearch
{
    public static int ReadOnlyIndex(ReadOnlySpan<byte> source, byte value) => source.IndexOfAnyExcept(value);

    public static int WritableIndex(Span<byte> source, byte value) => source.IndexOfAnyExcept(value);

    public static bool PrefixNonZero(ReadOnlySpan<byte> source) => source.Slice(0, 4).IndexOfAnyExcept((byte)0) >= 0;
}
