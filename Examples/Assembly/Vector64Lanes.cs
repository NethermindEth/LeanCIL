using System.Runtime.Intrinsics;
using System.Runtime.Intrinsics.Arm;

namespace Examples;

// The lane moves of a two-lane Keccak kernel: single 64-bit loads and stores through a vector's
// low lane, two-state rows built from two loads, and the zips that interleave two states.
public static class Vector64Lanes
{
    public static ulong LoadLow(ref ulong source) =>
        Vector64.LoadUnsafe(ref source).ToVector128Unsafe().GetElement(0);

    public static ulong LoadLowAt(ref ulong source, nuint lane) =>
        Vector64.LoadUnsafe(ref source, lane).ToVector128Unsafe().GetElement(0);

    public static void StoreLower(Vector128<ulong> value, ref ulong destination) =>
        value.GetLower().StoreUnsafe(ref destination);

    public static void StoreLowerAt(Vector128<ulong> value, ref ulong destination, nuint lane) =>
        value.GetLower().StoreUnsafe(ref destination, lane);

    // The upper lane is unspecified after ToVector128Unsafe; GetLower reads only the lower one.
    public static void CopyLane(ref ulong source, ref ulong destination, nuint lane) =>
        Vector64.LoadUnsafe(ref source, lane).ToVector128Unsafe().GetLower().StoreUnsafe(ref destination, lane);

    public static Vector128<ulong> LoadPair(ref ulong first, ref ulong second, nuint lane) =>
        Vector128.Create(Vector64.LoadUnsafe(ref first, lane), Vector64.LoadUnsafe(ref second, lane));

    public static Vector128<ulong> ZipLow(Vector128<ulong> left, Vector128<ulong> right) =>
        AdvSimd.Arm64.ZipLow(left, right);

    public static Vector128<ulong> ZipHigh(Vector128<ulong> left, Vector128<ulong> right) =>
        AdvSimd.Arm64.ZipHigh(left, right);

    public static Vector128<ulong> MultiplyWidening32(Vector128<ulong> left, Vector128<ulong> right) =>
        AdvSimd.MultiplyWideningLower(AdvSimd.ExtractNarrowingLower(left), AdvSimd.ExtractNarrowingLower(right));

    public static Vector128<long> RejectedSignedWidening(Vector128<long> left, Vector128<long> right) =>
        AdvSimd.MultiplyWideningLower(AdvSimd.ExtractNarrowingLower(left), AdvSimd.ExtractNarrowingLower(right));

    // Reading the upper lane of ToVector128Unsafe observes unspecified bits.
    public static ulong UnspecifiedUpper(ref ulong source) =>
        Vector64.LoadUnsafe(ref source).ToVector128Unsafe().GetElement(1);

    public static Vector128<uint> RejectedUInt32Zip(Vector128<uint> left, Vector128<uint> right) =>
        AdvSimd.Arm64.ZipLow(left, right);

    public static void RejectedByteLoad(ref byte source, ref byte destination) =>
        Vector64.LoadUnsafe(ref source).StoreUnsafe(ref destination);
}
