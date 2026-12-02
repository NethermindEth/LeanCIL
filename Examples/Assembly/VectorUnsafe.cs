using System;
using System.Runtime.InteropServices;
using System.Runtime.Intrinsics;

namespace Examples;

public static class VectorUnsafe
{
    public static Vector128<byte> Load128Byte(ref byte source) =>
        Vector128.LoadUnsafe(ref source);

    public static void Store128Byte(Vector128<byte> source, ref byte destination) =>
        source.StoreUnsafe(ref destination);

    public static Vector128<byte> Load128ByteAt(ref byte source, nuint offset) =>
        Vector128.LoadUnsafe(ref source, offset);

    public static void Store128ByteAt(Vector128<byte> source, ref byte destination, nuint offset) =>
        source.StoreUnsafe(ref destination, offset);

    public static Vector128<int> Load128Int32(ref int source) =>
        Vector128.LoadUnsafe(ref source);

    public static void Store128Int32(Vector128<int> source, ref int destination) =>
        source.StoreUnsafe(ref destination);

    public static Vector128<int> Load128Int32At(ref int source, nuint offset) =>
        Vector128.LoadUnsafe(ref source, offset);

    public static void Store128Int32At(Vector128<int> source, ref int destination, nuint offset) =>
        source.StoreUnsafe(ref destination, offset);

    public static Vector128<uint> Load128UInt32(ref uint source) =>
        Vector128.LoadUnsafe(ref source);

    public static void Store128UInt32(Vector128<uint> source, ref uint destination) =>
        source.StoreUnsafe(ref destination);

    public static Vector128<uint> Load128UInt32At(ref uint source, nuint offset) =>
        Vector128.LoadUnsafe(ref source, offset);

    public static void Store128UInt32At(Vector128<uint> source, ref uint destination, nuint offset) =>
        source.StoreUnsafe(ref destination, offset);

    public static Vector128<long> Load128Int64(ref long source) =>
        Vector128.LoadUnsafe(ref source);

    public static void Store128Int64(Vector128<long> source, ref long destination) =>
        source.StoreUnsafe(ref destination);

    public static Vector128<long> Load128Int64At(ref long source, nuint offset) =>
        Vector128.LoadUnsafe(ref source, offset);

    public static void Store128Int64At(Vector128<long> source, ref long destination, nuint offset) =>
        source.StoreUnsafe(ref destination, offset);

    public static Vector128<ulong> Load128UInt64(ref ulong source) =>
        Vector128.LoadUnsafe(ref source);

    public static void Store128UInt64(Vector128<ulong> source, ref ulong destination) =>
        source.StoreUnsafe(ref destination);

    public static Vector128<ulong> Load128UInt64At(ref ulong source, nuint offset) =>
        Vector128.LoadUnsafe(ref source, offset);

    public static void Store128UInt64At(Vector128<ulong> source, ref ulong destination, nuint offset) =>
        source.StoreUnsafe(ref destination, offset);

    public static Vector256<byte> Load256Byte(ref byte source) =>
        Vector256.LoadUnsafe(ref source);

    public static void Store256Byte(Vector256<byte> source, ref byte destination) =>
        source.StoreUnsafe(ref destination);

    public static Vector256<byte> Load256ByteAt(ref byte source, nuint offset) =>
        Vector256.LoadUnsafe(ref source, offset);

    public static void Store256ByteAt(Vector256<byte> source, ref byte destination, nuint offset) =>
        source.StoreUnsafe(ref destination, offset);

    public static Vector256<int> Load256Int32(ref int source) =>
        Vector256.LoadUnsafe(ref source);

    public static void Store256Int32(Vector256<int> source, ref int destination) =>
        source.StoreUnsafe(ref destination);

    public static Vector256<int> Load256Int32At(ref int source, nuint offset) =>
        Vector256.LoadUnsafe(ref source, offset);

    public static void Store256Int32At(Vector256<int> source, ref int destination, nuint offset) =>
        source.StoreUnsafe(ref destination, offset);

    public static Vector256<uint> Load256UInt32(ref uint source) =>
        Vector256.LoadUnsafe(ref source);

    public static void Store256UInt32(Vector256<uint> source, ref uint destination) =>
        source.StoreUnsafe(ref destination);

    public static Vector256<uint> Load256UInt32At(ref uint source, nuint offset) =>
        Vector256.LoadUnsafe(ref source, offset);

    public static void Store256UInt32At(Vector256<uint> source, ref uint destination, nuint offset) =>
        source.StoreUnsafe(ref destination, offset);

    public static Vector256<long> Load256Int64(ref long source) =>
        Vector256.LoadUnsafe(ref source);

    public static void Store256Int64(Vector256<long> source, ref long destination) =>
        source.StoreUnsafe(ref destination);

    public static Vector256<long> Load256Int64At(ref long source, nuint offset) =>
        Vector256.LoadUnsafe(ref source, offset);

    public static void Store256Int64At(Vector256<long> source, ref long destination, nuint offset) =>
        source.StoreUnsafe(ref destination, offset);

    public static Vector256<ulong> Load256UInt64(ref ulong source) =>
        Vector256.LoadUnsafe(ref source);

    public static void Store256UInt64(Vector256<ulong> source, ref ulong destination) =>
        source.StoreUnsafe(ref destination);

    public static Vector256<ulong> Load256UInt64At(ref ulong source, nuint offset) =>
        Vector256.LoadUnsafe(ref source, offset);

    public static void Store256UInt64At(Vector256<ulong> source, ref ulong destination, nuint offset) =>
        source.StoreUnsafe(ref destination, offset);

    // The runtime libraries' indexed loop: an int index widened to a native offset, then a scalar tail.
    public static void Complement(Span<uint> words)
    {
        ref uint start = ref MemoryMarshal.GetReference(words);
        int offset = 0;
        while (words.Length - offset >= Vector128<uint>.Count)
        {
            Vector128<uint> complement = ~Vector128.LoadUnsafe(ref start, (nuint)offset);
            Vector128.StoreUnsafe(complement, ref start, (nuint)offset);
            offset += Vector128<uint>.Count;
        }
        for (; offset < words.Length; offset++)
        {
            words[offset] = ~words[offset];
        }
    }

    public static void RejectedBoolean(ref bool source) =>
        _ = Vector128.LoadUnsafe(ref source);

    public static void RejectedNative(ref nuint source) =>
        _ = Vector256.LoadUnsafe(ref source);

    public static void RejectedNarrow(ref byte source) =>
        _ = Vector64.LoadUnsafe(ref source);

    public static void RejectedWide(ref byte source) =>
        _ = Vector512.LoadUnsafe(ref source);
}
