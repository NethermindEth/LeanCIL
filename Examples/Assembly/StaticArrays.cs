using System;

namespace Examples;

// Readonly primitive arrays with fixed references and either fixed or writable elements.
public static class StaticArrays
{
    // The constructor fixes the reference. Overwrite can change the elements after initialization.
    private static readonly long[] Limbs = [1, -2, 3, long.MinValue];
    private static readonly byte[] Table = [0x01, 0x23, 0x45, 0x67, 0x89, 0xAB, 0xCD, 0xEF, 0x10, 0x32];
    private static readonly byte[] Zeros = new byte[32];
    private static readonly ulong[] Words = [0x0123456789ABCDEF, 0xFEDCBA9876543210, 1];
    private static readonly short[] Signed = [-1, 2];
    private static readonly int[] Sparse = [0, 0, 0, 7];
    [ThreadStatic] private static int perThread;
    [ThreadStatic] private static byte[]? perThreadBuffer;

    // Rejected: only one-dimensional arrays of integers, Boolean or char declared by non-generic types load.
    private static readonly string[] Names = ["a"];
    private static readonly Word256[] Structs = new Word256[1];
    private static readonly int[,] Grid = new int[1, 1];

    public static byte ReadTable(int index) => Table[index];
    public static long At(int index) => Limbs[index];
    public static int Length() => Limbs.Length + Table.Length;
    public static long Mixed(int index) => Limbs[index] + Table[index];

    public static long Overwrite(long value)
    {
        Limbs[1] = value;
        return Limbs[1];
    }

    public static int TableLength() => Table.Length;
    public static int ZerosLength() => Zeros.Length;
    public static byte ReadZeros(int index) => Zeros[index];
    public static ulong ReadWords(int index) => Words[index];
    public static int ReadSigned(int index) => Signed[index];
    public static int ReadSparse(int index) => Sparse[index];
    public static byte FirstOf() => ((ReadOnlySpan<byte>)Table)[0];

    public static int ReadPerThread() => perThread;
    public static void WritePerThread(int value) => perThread = value;
    public static byte[] Buffer() => perThreadBuffer ??= new byte[65];

    public static int NamesLength() => Names.Length;
    public static int StructsLength() => Structs.Length;
    public static int GridLength() => Grid.Length;
    public static int GenericLength() => GenericTable<int>.Items.Length;

    private static class GenericTable<T>
    {
        internal static readonly T[] Items = [];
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
