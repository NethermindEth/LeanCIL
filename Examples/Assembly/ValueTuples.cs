namespace Examples;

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

    public static (uint, uint, uint) Replace(uint first, uint second, uint third)
    {
        var words = Words(first, second, third);
        words.Item2 = first ^ third;
        return words;
    }
}
