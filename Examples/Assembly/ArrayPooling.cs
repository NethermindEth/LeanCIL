using System;
using System.Buffers;

namespace Examples;

public static class ArrayPooling
{
    public static byte[] RentBytes(int minimumLength)
    {
        return ArrayPool<byte>.Shared.Rent(minimumLength);
    }

    public static char[] RentCharacters(int minimumLength)
    {
        return ArrayPool<char>.Shared.Rent(minimumLength);
    }

    public static int[] RentIntegers(int minimumLength)
    {
        return ArrayPool<int>.Shared.Rent(minimumLength);
    }

    public static void ReturnBytes(byte[] buffer, bool clear)
    {
        ArrayPool<byte>.Shared.Return(buffer, clear);
    }

    public static int FinallyReturns(int minimumLength, int divisor)
    {
        var buffer = ArrayPool<byte>.Shared.Rent(minimumLength);
        try
        {
            buffer.AsSpan().Fill(37);
            return buffer[0] / divisor;
        }
        finally
        {
            ArrayPool<byte>.Shared.Return(buffer, clearArray: true);
        }
    }

    public static int EarlyReturn(int minimumLength, bool early)
    {
        var buffer = ArrayPool<byte>.Shared.Rent(minimumLength);
        try
        {
            if (early)
            {
                return minimumLength;
            }

            buffer[0] = 23;
            return buffer[0];
        }
        finally
        {
            ArrayPool<byte>.Shared.Return(buffer);
        }
    }

    public static int ForgotToReturn(int minimumLength)
    {
        var buffer = ArrayPool<byte>.Shared.Rent(minimumLength);
        buffer[0] = 41;
        return buffer[0];
    }

    public static int RentFromField(int minimumLength)
    {
        var holder = new PoolHolder { Pool = ArrayPool<byte>.Shared };
        var buffer = holder.Pool.Rent(minimumLength);
        var capacity = buffer.Length;
        holder.Pool.Return(buffer);
        return capacity;
    }

    public static void ReturnTwice(int minimumLength)
    {
        var buffer = ArrayPool<byte>.Shared.Rent(minimumLength);
        ArrayPool<byte>.Shared.Return(buffer);
        ArrayPool<byte>.Shared.Return(buffer);
    }

    public static byte ReadReturnedSpan(int minimumLength)
    {
        var buffer = ArrayPool<byte>.Shared.Rent(minimumLength);
        var span = buffer.AsSpan();
        span[0] = 19;
        ArrayPool<byte>.Shared.Return(buffer);
        return span[0];
    }

    public static void WriteReturnedSpan(int minimumLength)
    {
        var buffer = ArrayPool<byte>.Shared.Rent(minimumLength);
        var span = buffer.AsSpan();
        ArrayPool<byte>.Shared.Return(buffer);
        span[0] = 19;
    }

    public static void ReturnUnrented(byte[] buffer)
    {
        ArrayPool<byte>.Shared.Return(buffer);
    }

    public static void ReturnNewArray(int length)
    {
        ArrayPool<byte>.Shared.Return(new byte[length]);
    }

    public static void ReturnToPool(ArrayPool<byte> pool, byte[] buffer)
    {
        pool.Return(buffer);
    }

    public static void ReturnNull(ArrayPool<byte> pool)
    {
        pool.Return(null!);
    }

    public static void NestedFinally(int outerLength, int innerLength)
    {
        var outer = ArrayPool<byte>.Shared.Rent(outerLength);
        try
        {
            var inner = ArrayPool<byte>.Shared.Rent(innerLength);
            try
            {
                outer[0] = 1;
                inner[0] = 2;
            }
            finally
            {
                ArrayPool<byte>.Shared.Return(inner, clearArray: true);
            }
        }
        finally
        {
            ArrayPool<byte>.Shared.Return(outer, clearArray: true);
        }
    }

    public static string[] ReferenceElements(int length)
    {
        return ArrayPool<string>.Shared.Rent(length);
    }

    public static void FloatingElements(int length)
    {
        _ = ArrayPool<double>.Shared.Rent(length);
    }

    public static byte[] CustomPool(int length)
    {
        return ArrayPool<byte>.Create().Rent(length);
    }
}

/// <summary>A class holding a shared pool in an instance field, stored and loaded around each call.</summary>
public sealed class PoolHolder
{
    public ArrayPool<byte> Pool = null!;
}
