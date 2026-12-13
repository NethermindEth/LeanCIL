using System;

namespace Examples;

public static class SpanSequenceEquals
{
    public static bool Equal(ReadOnlySpan<byte> left, ReadOnlySpan<byte> right) => left.SequenceEqual(right);

    public static bool EqualWritable(Span<byte> left, ReadOnlySpan<byte> right) => left.SequenceEqual(right);

    public static bool EqualLongs(ReadOnlySpan<ulong> left, ReadOnlySpan<ulong> right) => left.SequenceEqual(right);
}
