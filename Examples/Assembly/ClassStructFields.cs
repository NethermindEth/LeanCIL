using System;
using System.Runtime.CompilerServices;
using System.Runtime.InteropServices;

namespace Examples;

/// <summary>A 16-byte key of two words, held inline by a class instance.</summary>
[StructLayout(LayoutKind.Sequential)]
public struct HeldKey
{
    /// <summary>The low word.</summary>
    public ulong Low;

    /// <summary>The high word.</summary>
    public ulong High;
}

/// <summary>A class whose struct-typed field has storage of its own.</summary>
public sealed class KeyHolder
{
    /// <summary>The held key.</summary>
    public HeldKey Key;

    /// <summary>A word after the key.</summary>
    public ulong Count;
}

/// <summary>Reads, writes, addresses and spans over a struct-typed class field.</summary>
public static class ClassStructFields
{
    /// <summary>Reads the high word through the field's address.</summary>
    public static ulong HighOf(KeyHolder holder) => holder.Key.High;

    /// <summary>Copies the key out of the instance, then reads its high word.</summary>
    public static ulong CopyHigh(KeyHolder holder)
    {
        HeldKey key = holder.Key;
        return key.High;
    }

    /// <summary>Copies one instance's key into another and reads back the low word.</summary>
    public static ulong Store(KeyHolder target, KeyHolder source)
    {
        target.Key = source.Key;
        return target.Key.Low;
    }

    /// <summary>The byte at <paramref name="index"/> of a span over the field.</summary>
    public static byte ByteAt(KeyHolder holder, int index) =>
        MemoryMarshal.AsBytes(new Span<HeldKey>(ref holder.Key))[index];

    /// <summary>Reads the word just past the field, which the field's own bounds refuse.</summary>
    public static ulong PastField(KeyHolder holder) => Unsafe.Add(ref holder.Key.High, 1);

    /// <summary>A fresh instance whose zeroed key gets a high word.</summary>
    public static ulong Fresh(ulong high)
    {
        var holder = new KeyHolder();
        holder.Key.High = high;
        return holder.Key.High + holder.Key.Low;
    }
}
