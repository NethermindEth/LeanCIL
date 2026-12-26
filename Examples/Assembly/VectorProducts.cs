using System.Runtime.Intrinsics;

namespace Examples;

public static class VectorProducts
{
    public static Vector128<ulong> Multiply128(Vector128<ulong> left, Vector128<ulong> right) => left * right;

    public static Vector256<ulong> Multiply256(Vector256<ulong> left, Vector256<ulong> right) => left * right;

    // Only the ulong product of two vectors has a model.
    public static Vector128<uint> RejectedUInt32Product(Vector128<uint> left, Vector128<uint> right) => left * right;

    public static Vector256<long> RejectedInt64Product(Vector256<long> left, Vector256<long> right) => left * right;

    public static Vector128<ulong> RejectedScalarProduct(Vector128<ulong> left, ulong right) => left * right;
}
