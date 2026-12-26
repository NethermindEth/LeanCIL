using System.Collections.Generic;

namespace Examples;

public static class Lists
{
    public static int AddAndRead(int first, int second, int index)
    {
        var list = new List<int>();
        list.Add(first);
        list.Add(second);
        return list[index] + list.Count;
    }

    public static int Overwrite(int capacity, int index, int value)
    {
        var list = new List<int>(capacity);
        list.Add(1);
        list.Add(2);
        list[index] = value;
        return list[0] * 10 + list[1];
    }

    public static int CountAfterClear(int value)
    {
        var list = new List<int>();
        list.Add(value);
        list.Clear();
        list.Add(value);
        list.Add(value);
        return list.Count;
    }

    public static byte NarrowElements(int value)
    {
        var list = new List<byte>();
        list.Add((byte)value);
        return list[0];
    }

    public static int MixedElements(int value)
    {
        var longs = new List<long>();
        longs.Add(value * 3L);
        var chars = new List<char>();
        chars.Add((char)value);
        var flags = new List<bool>();
        flags.Add(value > 0);
        return (int)(longs[0] >> 1) + chars[0] + (flags[0] ? 1000 : 0);
    }

    public static int SignedElements(int value)
    {
        var bytes = new List<sbyte>();
        bytes.Add((sbyte)value);
        var shorts = new List<short>();
        shorts.Add((short)value);
        return bytes[0] + shorts[0] * 1000;
    }

    public static int NativeElements(int value)
    {
        var signed = new List<nint>();
        signed.Add(value);
        var unsigned = new List<nuint>();
        unsigned.Add((nuint)(uint)value);
        return (int)signed[0] + (int)(uint)unsigned[0];
    }

    public static int NullReceiver(int value)
    {
        List<int>? list = null;
        if (value > 0) list = new List<int>();
        return list!.Count;
    }

    public static int Capacity(int capacity)
    {
        var list = new List<int>(capacity);
        return list.Count;
    }

    public static int ReferenceElements(string value)
    {
        var list = new List<string>();
        list.Add(value);
        return list.Count;
    }

    public static int InsertFront(int value)
    {
        var list = new List<int>();
        list.Insert(0, value);
        return list.Count;
    }
}
