using System;
using System.Runtime.CompilerServices;

namespace Examples;

// Typed catch and finally handlers around instructions whose faults make the runtime throw. Each method returns a
// number that says which handler ran.
public static class FaultHandlers
{
    // 1 for an overflow, 2 for a zero divisor and 0 for a quotient.
    public static uint Classify(int left, int right)
    {
        var quotient = 0;
        try
        {
            quotient = left / right;
        }
        catch (OverflowException)
        {
            return 1;
        }
        catch (DivideByZeroException)
        {
            return 2;
        }
        return quotient == int.MinValue ? 3u : 0;
    }

    // The base class of both arithmetic faults takes an overflowing sum and a zero divisor.
    public static uint BaseClass(int left, int right)
    {
        try
        {
            return (uint)(checked(left + right) / right);
        }
        catch (ArithmeticException)
        {
            return uint.MaxValue;
        }
    }

    // A catch of another class lets both arithmetic faults leave the method.
    public static uint Unrelated(int left, int right)
    {
        try
        {
            return (uint)(checked(left + right) / right);
        }
        catch (NullReferenceException)
        {
            return uint.MaxValue;
        }
    }

    // The finally adds 1 before the outer catch adds 2.
    public static uint Cleaned(int left, int right)
    {
        var steps = 0u;
        try
        {
            try
            {
                steps = (uint)(left / right) & 4;
            }
            finally
            {
                steps++;
            }
        }
        catch (DivideByZeroException)
        {
            steps += 2;
        }
        return steps;
    }

    // The fault of the callee enters the handler of its caller.
    public static uint Forwarded(uint left, uint right)
    {
        try
        {
            return Remainder(left, right);
        }
        catch (SystemException)
        {
            return uint.MaxValue;
        }
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static uint Remainder(uint left, uint right) => left % right;

    // The least signed number has no magnitude in its type.
    public static uint Magnitude(int value)
    {
        try
        {
            return (uint)Math.Abs(value);
        }
        catch (OverflowException)
        {
            return uint.MaxValue;
        }
    }

    // An unset reference faults at the read, and the finally adds 1 before the outer catch adds 2.
    public static ulong Read(in ulong value, bool present)
    {
        scoped ref readonly ulong selected = ref Unsafe.NullRef<ulong>();
        if (present) selected = ref value;
        var steps = 0ul;
        try
        {
            try
            {
                steps = selected & 4;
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

    public static ulong ReadField()
    {
        try
        {
            return Unsafe.NullRef<FourLimbs>().B;
        }
        catch (NullReferenceException)
        {
            return 1;
        }
    }

    public static ulong FieldAddress()
    {
        try
        {
            return Unsafe.IsNullRef(ref Unsafe.NullRef<FourLimbs>().B) ? 2u : 3u;
        }
        catch (NullReferenceException)
        {
            return 1;
        }
    }

    public static ulong Write(ulong value)
    {
        try
        {
            Unsafe.NullRef<ulong>() = value;
            return 0;
        }
        catch (SystemException)
        {
            return 1;
        }
    }

    public static ulong WriteField(ulong value)
    {
        try
        {
            Unsafe.NullRef<FourLimbs>().B = value;
            return 0;
        }
        catch (Exception)
        {
            return 1;
        }
    }

    public static ulong Clear()
    {
        try
        {
            Unsafe.NullRef<FourLimbs>() = default;
            return 0;
        }
        catch (NullReferenceException)
        {
            return 1;
        }
    }

    public static ulong ReadUnrelated()
    {
        try
        {
            return Unsafe.NullRef<ulong>();
        }
        catch (ArithmeticException)
        {
            return 1;
        }
    }
}
