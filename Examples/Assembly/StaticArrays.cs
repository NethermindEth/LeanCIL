namespace Examples;

// Static readonly arrays of primitives: loads read the caller's array, whose contents the
// static constructor fixes.
public static class StaticArrays
{
    private static readonly long[] Limbs = [1, -2, 3, long.MinValue];
    private static readonly byte[] Table = [7, 8, 9];

    public static long At(int index) => Limbs[index];

    public static int Length() => Limbs.Length + Table.Length;

    public static long Mixed(int index) => Limbs[index] + Table[index];

    // Writes go to the caller's array, as they do to the runtime one.
    public static long Overwrite(long value)
    {
        Limbs[1] = value;
        return Limbs[1];
    }
}

// Each method loads a static array extraction rejects.
public static class StaticArrayRejections
{
    private static readonly string[] Names = ["a"];
    private static readonly long[,] Grid = new long[1, 1];
    private static long[] mutable = [1];
    private static readonly long[] Stored = [1];
    private static readonly long[] Single = [1];

    static StaticArrayRejections() => Stored = [2];

    public static int Reference() => Names.Length;
    public static long Rectangular() => Grid[0, 0];
    public static long Mutable() => mutable[0];
    public static long Twice() => Stored[0];
    public static long Address() => First(in Single);

    private static long First(in long[] values) => values[0];
}
