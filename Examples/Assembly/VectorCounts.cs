using System.Runtime.Intrinsics;

namespace Examples;

public static class VectorCounts
{
    public static int Byte128() => Vector128<byte>.Count;
    public static int Int32128() => Vector128<int>.Count;
    public static int UInt32128() => Vector128<uint>.Count;
    public static int Int64128() => Vector128<long>.Count;
    public static int UInt64128() => Vector128<ulong>.Count;
    public static int Byte256() => Vector256<byte>.Count;
    public static int Int32256() => Vector256<int>.Count;
    public static int UInt32256() => Vector256<uint>.Count;
    public static int Int64256() => Vector256<long>.Count;
    public static int UInt64256() => Vector256<ulong>.Count;

    public static int Boolean128() => Vector128<bool>.Count;
    public static int Double128() => Vector128<double>.Count;
    public static int Native128() => Vector128<nuint>.Count;
    public static int Byte64() => Vector64<byte>.Count;
    public static int Byte512() => Vector512<byte>.Count;
}
