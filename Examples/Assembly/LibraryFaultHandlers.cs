using System;
using System.Buffers.Binary;
using System.Runtime.CompilerServices;
using System.Runtime.InteropServices;
using System.Runtime.Intrinsics;

namespace Examples;

// Library operations that access memory through an address. The address is null unless `present` is set, and each
// handler returns a number that says it ran.
public static partial class FaultHandlers
{
    // A block of no bytes accesses nothing, so a null source passes.
    public static ulong CopyFromNull(ref ulong value, bool present, uint count)
    {
        ref var source = ref present ? ref value : ref Unsafe.NullRef<ulong>();
        var copy = 0ul;
        try
        {
            Unsafe.CopyBlock(ref Unsafe.As<ulong, byte>(ref copy), ref Unsafe.As<ulong, byte>(ref source), count);
            return copy;
        }
        catch (NullReferenceException)
        {
            return NullAccess;
        }
    }

    public static ulong CopyToNull(ref ulong value, bool present, uint count)
    {
        ref var destination = ref present ? ref value : ref Unsafe.NullRef<ulong>();
        var copy = 5ul;
        try
        {
            Unsafe.CopyBlock(ref Unsafe.As<ulong, byte>(ref destination), ref Unsafe.As<ulong, byte>(ref copy), count);
            return value;
        }
        catch (SystemException)
        {
            return NullAccess;
        }
    }

    // The finally adds 1 before the outer catch adds 2.
    public static ulong FillNull(ref ulong value, bool present, uint count)
    {
        ref var destination = ref present ? ref value : ref Unsafe.NullRef<ulong>();
        var steps = 0ul;
        try
        {
            try
            {
                Unsafe.InitBlock(ref Unsafe.As<ulong, byte>(ref destination), 1, count);
            }
            finally
            {
                steps++;
            }
        }
        catch (NullReferenceException)
        {
            steps += 2;
        }
        return steps;
    }

    public static ulong CopyUnalignedBlock(ref ulong value, bool present, uint count)
    {
        ref var source = ref present ? ref value : ref Unsafe.NullRef<ulong>();
        var copy = 0ul;
        try
        {
            Unsafe.CopyBlockUnaligned(ref Unsafe.As<ulong, byte>(ref copy), ref Unsafe.As<ulong, byte>(ref source),
                count);
            return copy;
        }
        catch (NullReferenceException)
        {
            return NullAccess;
        }
    }

    public static ulong FillUnalignedBlock(ref ulong value, bool present, uint count)
    {
        ref var destination = ref present ? ref value : ref Unsafe.NullRef<ulong>();
        try
        {
            Unsafe.InitBlockUnaligned(ref Unsafe.As<ulong, byte>(ref destination), 1, count);
            return value;
        }
        catch (Exception)
        {
            return NullAccess;
        }
    }

    public static ulong CopyUnrelated(ref ulong value)
    {
        try
        {
            Unsafe.CopyBlock(ref Unsafe.As<ulong, byte>(ref value), ref Unsafe.NullRef<byte>(), 8);
            return 0;
        }
        catch (ArithmeticException)
        {
            return NullAccess;
        }
    }

    public static ulong ReadUnaligned(ref ulong value, bool present)
    {
        ref var source = ref present ? ref value : ref Unsafe.NullRef<ulong>();
        var steps = 0ul;
        try
        {
            try
            {
                steps = Unsafe.ReadUnaligned<ulong>(ref Unsafe.As<ulong, byte>(ref source)) & 4;
            }
            finally
            {
                steps++;
            }
        }
        catch (NullReferenceException)
        {
            steps += 2;
        }
        return steps;
    }

    public static ulong WriteUnaligned(ref ulong value, bool present)
    {
        ref var destination = ref present ? ref value : ref Unsafe.NullRef<ulong>();
        try
        {
            Unsafe.WriteUnaligned(ref Unsafe.As<ulong, byte>(ref destination), 6ul);
            return value;
        }
        catch (SystemException)
        {
            return NullAccess;
        }
    }

    public static unsafe ulong ReadPointer(ulong* address)
    {
        try
        {
            return Unsafe.Read<ulong>(address);
        }
        catch (NullReferenceException)
        {
            return NullAccess;
        }
    }

    public static unsafe ulong WritePointer(ulong* address)
    {
        try
        {
            Unsafe.Write(address, 6ul);
            return *address;
        }
        catch (NullReferenceException)
        {
            return NullAccess;
        }
    }

    public static ulong LoadVector(ref ulong value, bool present)
    {
        ref var source = ref present ? ref value : ref Unsafe.NullRef<ulong>();
        var copy = 5ul;
        try
        {
            Vector64.LoadUnsafe(ref source).StoreUnsafe(ref copy);
            return copy;
        }
        catch (NullReferenceException)
        {
            return NullAccess;
        }
    }

    public static ulong StoreVector(ref ulong value, bool present)
    {
        ref var destination = ref present ? ref value : ref Unsafe.NullRef<ulong>();
        var copy = 6ul;
        try
        {
            Vector64.LoadUnsafe(ref copy).StoreUnsafe(ref destination);
            return value;
        }
        catch (SystemException)
        {
            return NullAccess;
        }
    }

    public static ulong LoadWideVector()
    {
        try
        {
            return Vector256.LoadUnsafe(ref Unsafe.NullRef<ulong>()) == Vector256<ulong>.Zero ? 1u : 0u;
        }
        catch (NullReferenceException)
        {
            return NullAccess;
        }
    }

    public static ulong StoreVectorAtOffset()
    {
        try
        {
            Vector128<ulong>.Zero.StoreUnsafe(ref Unsafe.NullRef<ulong>(), 0);
            return 0;
        }
        catch (NullReferenceException)
        {
            return NullAccess;
        }
    }

    // The division faults before the store of the remainder.
    public static ulong StoreRemainder(ref ulong value, bool present, int divisor)
    {
        ref var remainder = ref present ? ref Unsafe.As<ulong, int>(ref value) : ref Unsafe.NullRef<int>();
        try
        {
            return (uint)Math.DivRem(17, divisor, out remainder);
        }
        catch (NullReferenceException)
        {
            return NullAccess;
        }
        catch (DivideByZeroException)
        {
            return ZeroDivisor;
        }
    }

    public static ulong StoreLowProduct(ref ulong value, bool present)
    {
        ref var low = ref present ? ref value : ref Unsafe.NullRef<ulong>();
        try
        {
            return Math.BigMul(1ul << 63, 6, out low);
        }
        catch (NullReferenceException)
        {
            return NullAccess;
        }
    }

    // A short span still stores zero through the out reference.
    public static ulong TryReadNumber(ref ulong value, bool present, int length)
    {
        ref var result = ref present ? ref value : ref Unsafe.NullRef<ulong>();
        var source = 6ul;
        try
        {
            return BinaryPrimitives.TryReadUInt64LittleEndian(Bytes(ref source, length), out result) ? 1u : 0u;
        }
        catch (NullReferenceException)
        {
            return NullAccess;
        }
    }

    public static ulong TryReadValue(ref ulong value, bool present, int length)
    {
        ref var result = ref present ? ref value : ref Unsafe.NullRef<ulong>();
        var source = 6ul;
        try
        {
            return MemoryMarshal.TryRead(Bytes(ref source, length), out result) ? 1u : 0u;
        }
        catch (NullReferenceException)
        {
            return NullAccess;
        }
    }

    // A short span is refused before the read of the value.
    public static ulong TryWriteValue(ref ulong value, bool present, int length)
    {
        ref var source = ref present ? ref value : ref Unsafe.NullRef<ulong>();
        var target = 0ul;
        try
        {
            return MemoryMarshal.TryWrite(Bytes(ref target, length), in source) ? 1u : 0u;
        }
        catch (NullReferenceException)
        {
            return NullAccess;
        }
    }

    public static ulong WriteValue(ref ulong value, bool present)
    {
        ref var source = ref present ? ref value : ref Unsafe.NullRef<ulong>();
        var target = 0ul;
        try
        {
            MemoryMarshal.Write(Bytes(ref target, sizeof(ulong)), in source);
            return target;
        }
        catch (NullReferenceException)
        {
            return NullAccess;
        }
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    static Span<byte> Bytes(ref ulong value, int length) =>
        MemoryMarshal.CreateSpan(ref Unsafe.As<ulong, byte>(ref value), length);

    public static ulong CompareNull(ref ulong value, bool present)
    {
        ref var receiver = ref present ? ref value : ref Unsafe.NullRef<ulong>();
        try
        {
            return (uint)receiver.CompareTo(0ul);
        }
        catch (NullReferenceException)
        {
            return NullAccess;
        }
    }

    public static ulong NullableState()
    {
        try
        {
            return Unsafe.NullRef<ulong?>().HasValue ? 1u : 0u;
        }
        catch (NullReferenceException)
        {
            return NullAccess;
        }
    }

    public static ulong NullableValue()
    {
        try
        {
            return Unsafe.NullRef<ulong?>()!.Value;
        }
        catch (InvalidOperationException)
        {
            return 1;
        }
        catch (NullReferenceException)
        {
            return NullAccess;
        }
    }

    public static ulong NullableDefault()
    {
        try
        {
            return Unsafe.NullRef<ulong?>().GetValueOrDefault();
        }
        catch (NullReferenceException)
        {
            return NullAccess;
        }
    }

    public static ulong NullableFallback(ulong fallback)
    {
        try
        {
            return Unsafe.NullRef<ulong?>().GetValueOrDefault(fallback);
        }
        catch (NullReferenceException)
        {
            return NullAccess;
        }
    }
}
