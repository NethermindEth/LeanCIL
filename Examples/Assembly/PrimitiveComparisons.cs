namespace Examples;

/// <summary>
/// <c>CompareTo(T)</c> on primitive integers. The narrow types return the difference of the values and the wide
/// types the sign of the comparison.
/// </summary>
public static class PrimitiveComparisons
{
    /// <summary>Compares bytes read through readonly references.</summary>
    public static int Bytes(in byte left, in byte right) => left.CompareTo(right);

    /// <summary>Compares bytes through <see cref="Bytes"/>, passing the addresses of the arguments.</summary>
    public static int BytesOf(byte left, byte right) => Bytes(in left, in right);

    /// <summary>Compares signed bytes.</summary>
    public static int SignedBytes(sbyte left, sbyte right) => left.CompareTo(right);

    /// <summary>Compares 16-bit integers.</summary>
    public static int Shorts(short left, short right) => left.CompareTo(right);

    /// <summary>Compares unsigned 16-bit integers.</summary>
    public static int UnsignedShorts(ushort left, ushort right) => left.CompareTo(right);

    /// <summary>Compares 32-bit integers.</summary>
    public static int Ints(int left, int right) => left.CompareTo(right);

    /// <summary>Compares unsigned 32-bit integers.</summary>
    public static int UnsignedInts(uint left, uint right) => left.CompareTo(right);

    /// <summary>Compares 64-bit integers.</summary>
    public static int Longs(long left, long right) => left.CompareTo(right);

    /// <summary>Compares unsigned 64-bit integers.</summary>
    public static int UnsignedLongs(ulong left, ulong right) => left.CompareTo(right);
}
