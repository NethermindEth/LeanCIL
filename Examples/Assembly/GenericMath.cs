using System.Numerics;

namespace Examples;

// Text encoders write generic helpers over integer character types that convert through generic math.
// Closed over primitives, each call is the conversion the target primitive performs.
public static class GenericMath
{
    static TTo Convert<TFrom, TTo>(TFrom value)
        where TFrom : unmanaged, IBinaryInteger<TFrom> where TTo : unmanaged, IBinaryInteger<TTo> =>
        TTo.CreateTruncating(value);

    public static ulong NarrowByte(ulong value) => Convert<ulong, byte>(value);

    public static ulong NarrowChar(ulong value) => Convert<ulong, char>(value);

    public static ulong NarrowSignedByte(ulong value) => (ulong)(long)Convert<ulong, sbyte>(value);

    public static ulong WidenSigned(ulong value) => Convert<short, ulong>(Convert<ulong, short>(value));

    public static ulong WidenUnsigned(ulong value) => (ulong)Convert<uint, long>(Convert<ulong, uint>(value));
}
