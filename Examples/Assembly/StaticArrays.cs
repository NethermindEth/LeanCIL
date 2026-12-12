using System;

namespace Examples;

// Readonly primitive arrays fixed by the static constructor, as precompiles keep constant tables.
public static class StaticArrays
{
    public static readonly byte[] Table = [0x01, 0x23, 0x45, 0x67, 0x89, 0xAB, 0xCD, 0xEF, 0x10, 0x32];
    public static readonly byte[] Zeros = new byte[32];
    public static readonly ulong[] Words = [0x0123456789ABCDEF, 0xFEDCBA9876543210, 1];
    public static readonly short[] Signed = [-1, 2];
    public static readonly int[] Sparse = [0, 0, 0, 7];
    [ThreadStatic] private static int perThread;
    [ThreadStatic] private static byte[]? perThreadBuffer;

    public static byte ReadTable(int index) => Table[index];
    public static int TableLength() => Table.Length;
    public static int ZerosLength() => Zeros.Length;
    public static byte ReadZeros(int index) => Zeros[index];
    public static ulong ReadWords(int index) => Words[index];
    public static int ReadSigned(int index) => Signed[index];
    public static int ReadSparse(int index) => Sparse[index];
    public static byte FirstOf() => Table.AsSpan()[0];

    // A write into a constant table faults: its storage is read-only in the model.
    public static void WriteTable() => Table[0] = 0;

    public static int ReadPerThread() => perThread;
    public static void WritePerThread(int value) => perThread = value;
    public static byte[] Buffer() => perThreadBuffer ??= new byte[65];
}
