using System;
using System.Buffers;

namespace Examples;

public static class ReadOnlyMemories
{
    public static int First(ReadOnlyMemory<byte> memory) => memory.Length > 0 ? memory.Span[0] : -1;

    public static int SliceAt(ReadOnlyMemory<byte> memory, int start, int index) => memory.Slice(start).Span[index];

    public static int RangeLength(ReadOnlyMemory<byte> memory, int start, int length) =>
        memory.Slice(start, length).Length;

    public static bool Empty(ReadOnlyMemory<byte> memory) => memory.IsEmpty;

    public static ReadOnlyMemory<byte> Wrap(byte[] array) => array;

    public static ReadOnlyMemory<byte> Construct(byte[] array, int start, int length) =>
        new ReadOnlyMemory<byte>(array, start, length);

    public static int ConstructInPlace(byte[] array, int start, int length)
    {
        var memory = new ReadOnlyMemory<byte>(array, start, length);
        return memory.Length;
    }

    public static int AsMemoryLength(byte[] array, int start) => array.AsMemory(start).Length;

    public static void Write(Memory<byte> memory, int index, byte value) => memory.Span[index] = value;

    public static ReadOnlyMemory<byte> ReadOnly(Memory<byte> memory) => memory;

    public static int DefaultLength()
    {
        ReadOnlyMemory<byte> memory = default;
        return memory.Length;
    }

    public static bool EmptyIsEmpty() => ReadOnlyMemory<byte>.Empty.IsEmpty;

    // A string-backed memory has char elements, which no model admits.
    public static int TextLength(string text) => text.AsMemory().Length;

    // A manager-backed memory comes from a virtual member, which no model admits.
    public static int ManagedLength(MemoryManager<byte> manager) => manager.Memory.Length;
}
