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
