using System.Runtime.CompilerServices;

namespace Examples;

// A tuple field aligns to its instance size capped at the pointer size: Triple at 4, Pair at 10 and 16 bytes in all.
public struct NestedTuples
{
    public byte Lead;
    public (byte, byte, byte) Triple;
    public byte Middle;
    public (byte, byte) Pair;
    public byte End;
}

// Value tuples built by their item-wise constructor and read or written through their items.
public static class ValueTuples
{
    public static (byte, byte, byte) Bytes(byte first, byte second, byte third) => (first, second, third);

    public static (short, short, short) Shorts(short first, short second, short third) => (first, second, third);

    public static (uint, uint, uint) Words(uint first, uint second, uint third) => (first, second, third);

    public static (ulong, ulong, ulong) Longs(ulong first, ulong second, ulong third) => (first, second, third);

    public static (int, int) Pair(int first, int second) => (first, second);

    public static uint Deconstruct(uint first, uint second, uint third)
    {
        var (a, b, c) = Words(third, first, second);
        return (a - b) ^ c;
    }

    public static uint Nested(byte first, byte second, byte third)
    {
        var nested = new NestedTuples
        {
            Lead = first, Triple = Bytes(first, second, third), Middle = second, Pair = (third, first), End = third
        };
        return (uint)Unsafe.SizeOf<NestedTuples>() << 24 | (uint)Unsafe.ByteOffset(ref nested.Lead, ref nested.End) << 16 |
            (uint)nested.Triple.Item3 << 8 | nested.Pair.Item2;
    }

    public static (uint, uint, uint) Replace(uint first, uint second, uint third)
    {
        var words = Words(first, second, third);
        words.Item2 = first ^ third;
        return words;
    }
}
