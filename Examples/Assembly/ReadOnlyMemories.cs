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

    public static Memory<byte> WritableSlice(Memory<byte> memory, int start, int length) =>
        memory.Slice(start, length);

    public static Memory<byte> WritableSliceFrom(Memory<byte> memory, int start) => memory.Slice(start);

    public static int WritableLength(Memory<byte> memory) => memory.Length;

    public static bool WritableIsEmpty(Memory<byte> memory) => memory.IsEmpty;

    public static Memory<byte> WritableEmpty() => Memory<byte>.Empty;

    public static Memory<byte> WritableWrap(byte[] array) => array;

    public static Memory<byte> WritableConstruct(byte[] array, int start, int length) =>
        new Memory<byte>(array, start, length);

    public static Memory<byte> WritableConstructWhole(byte[] array) => new Memory<byte>(array);

    public static Memory<byte> AsMemoryWhole(byte[] array) => array.AsMemory();

    public static Memory<byte> AsMemoryCounted(byte[] array, int start, int length) => array.AsMemory(start, length);

    // With the default store replaced by a store of the argument, each moves a value between span and memory storage.
    public static int SpanIntoMemory(ReadOnlySpan<byte> span)
    {
        ReadOnlyMemory<byte> memory = default;
        return memory.Length;
    }

    public static int MemoryIntoSpan(ReadOnlyMemory<byte> memory)
    {
        ReadOnlySpan<byte> span = default;
        return span.Length;
    }

    public struct MemoryField
    {
        public ReadOnlyMemory<byte> Bytes;
    }

    public ref struct MemoryView
    {
        public ReadOnlyMemory<byte> Bytes;
    }

    public sealed class MemoryHolder
    {
        public ReadOnlyMemory<byte> Bytes;
    }

    public static ReadOnlyMemory<byte> FieldBytes(MemoryField value) => value.Bytes;

    public static ReadOnlyMemory<byte> ViewBytes(MemoryView value) => value.Bytes;

    public static ReadOnlyMemory<byte> HolderBytes(MemoryHolder holder) => holder.Bytes;

    public static int ElementLength(ReadOnlyMemory<byte>[] memories) => memories[0].Length;

    // A string-backed memory has char elements, which no model admits.
    public static int TextLength(string text) => text.AsMemory().Length;

    // `MemoryManager<T>` is an unsupported type, so a manager-backed memory cannot be formed.
    public static int ManagedLength(MemoryManager<byte> manager) => manager.Memory.Length;
}
