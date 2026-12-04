using System.Runtime.Intrinsics;

namespace Examples;

public static class ByteMasks
{
    public static uint Equal128(Vector128<byte> left, Vector128<byte> right) =>
        Vector128.ExtractMostSignificantBits(Vector128.Equals(left, right));

    public static uint Equal256(Vector256<byte> left, Vector256<byte> right) =>
        Vector256.ExtractMostSignificantBits(Vector256.Equals(left, right));
}
