using System;

namespace Examples;

/// <summary>A byref-like cursor over a read-only byte span held in a field.</summary>
public ref struct ByteCursor
{
    private readonly ReadOnlySpan<byte> _data;
    private int _position;

    public ByteCursor(ReadOnlySpan<byte> data)
    {
        _data = data;
        _position = 0;
    }

    public int Remaining()
    {
        ReadOnlySpan<byte> data = _data;
        return data.Length - _position;
    }

    public int Next()
    {
        ReadOnlySpan<byte> data = _data;
        return data[_position++];
    }
}

/// <summary>A byref-like writer over a writable byte span held in a field.</summary>
public ref struct ByteWriter
{
    private readonly Span<byte> _destination;
    private int _position;

    public ByteWriter(Span<byte> destination)
    {
        _destination = destination;
        _position = 0;
    }

    public void Put(byte value)
    {
        Span<byte> destination = _destination;
        destination[_position++] = value;
    }
}

public static class SpanFieldCursors
{
    public static int SumTwo(ReadOnlySpan<byte> data)
    {
        ByteCursor cursor = new(data);
        return cursor.Next() + cursor.Next();
    }

    public static int RemainingAfterOne(ReadOnlySpan<byte> data)
    {
        ByteCursor cursor = new(data);
        cursor.Next();
        return cursor.Remaining();
    }

    public static int SumOpened(ReadOnlySpan<byte> data)
    {
        ByteCursor cursor = Open(data);
        return cursor.Next() + cursor.Next();
    }

    public static int NextOfCopy(ReadOnlySpan<byte> data)
    {
        ByteCursor cursor = new(data);
        cursor.Next();
        return Peek(ref cursor) + cursor.Next();
    }

    public static int NextOfParameter(ReadOnlySpan<byte> data)
    {
        var cursor = new ByteCursor(data);
        cursor.Next();
        return ReadParameter(cursor) + cursor.Next();
    }

    static int ReadParameter(ByteCursor cursor) => cursor.Next();

    public static int RemainingAfterCopy(ReadOnlySpan<byte> data)
    {
        ByteCursor cursor = new(data);
        cursor.Next();
        ByteCursor copy = cursor;
        copy.Next();
        return cursor.Remaining() * 16 + copy.Remaining();
    }

    static ByteCursor Open(ReadOnlySpan<byte> data) => new(data);

    static int Peek(ref ByteCursor cursor)
    {
        ByteCursor copy = cursor;
        return copy.Next();
    }

    public static void PutTwo(Span<byte> destination, byte first, byte second)
    {
        ByteWriter writer = new(destination);
        writer.Put(first);
        writer.Put(second);
    }
}
