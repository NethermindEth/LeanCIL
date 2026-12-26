using System;

namespace Examples;

public static class SpanReverse
{
    public static void InPlace(Span<byte> bytes) => bytes.Reverse();

    public static byte First(Span<byte> bytes)
    {
        bytes.Reverse();
        return bytes[0];
    }

    public static void Middle(Span<byte> bytes) => bytes.Slice(1, 4).Reverse();
}
