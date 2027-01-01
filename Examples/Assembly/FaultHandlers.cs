using System;
using System.Runtime.CompilerServices;
using System.Runtime.InteropServices;

namespace Examples;

// Typed catch and finally handlers around instructions whose faults make the runtime throw. Each method returns a
// number that says which handler ran.
public static partial class FaultHandlers
{
    const uint Overflow = 1001, ZeroDivisor = 1002, NullAccess = 1003;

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

    // The remainder of the least signed number by minus one overflows as the quotient does.
    public static uint ClassifyRemainder(int left, int right)
    {
        try
        {
            return (uint)(left % right);
        }
        catch (OverflowException)
        {
            return Overflow;
        }
        catch (DivideByZeroException)
        {
            return ZeroDivisor;
        }
    }

    public static uint LibraryQuotient(int left, int right)
    {
        try
        {
            return (uint)Math.DivRem(left, right).Quotient;
        }
        catch (OverflowException)
        {
            return Overflow;
        }
        catch (DivideByZeroException)
        {
            return ZeroDivisor;
        }
    }

    // The null reference reaches the read as a parameter, in a call or in an inlined body.
    public static ulong ReadParameter(bool inlined)
    {
        try
        {
            return inlined ? LoadInlined(in Unsafe.NullRef<ulong>()) : Load(in Unsafe.NullRef<ulong>());
        }
        catch (NullReferenceException)
        {
            return NullAccess;
        }
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    static ulong Load(in ulong value) => value;

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    static ulong LoadInlined(in ulong value) => value;

    // The field is too far from the null address for the access itself to fault, so the JIT tests the address.
    public static ulong ReadFar()
    {
        try
        {
            return Unsafe.NullRef<FarField>().Last;
        }
        catch (NullReferenceException)
        {
            return NullAccess;
        }
    }

    public static ulong WriteFar(ulong value)
    {
        try
        {
            Unsafe.NullRef<FarField>().Last = value;
            return 0;
        }
        catch (NullReferenceException)
        {
            return NullAccess;
        }
    }

    // Nothing uses the value, the address or the quotient, and each still faults.
    public static ulong DiscardedRead()
    {
        try
        {
            Ignore(Unsafe.NullRef<ulong>());
            return 0;
        }
        catch (NullReferenceException)
        {
            return NullAccess;
        }
    }

    public static ulong DiscardedAddress()
    {
        try
        {
            Ignore(in Unsafe.NullRef<FourLimbs>().B);
            return 0;
        }
        catch (NullReferenceException)
        {
            return NullAccess;
        }
    }

    public static uint DiscardedQuotient(int left, int right)
    {
        try
        {
            Ignore((uint)(left / right));
            return 0;
        }
        catch (ArithmeticException)
        {
            return ZeroDivisor;
        }
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    static void Ignore(ulong value) { }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    static void Ignore(in ulong value) { }

    // The handler reads what the protected range stored before the fault.
    public static ulong StoreThenRead(ref ulong target)
    {
        try
        {
            target = 5;
            target = Unsafe.NullRef<ulong>();
            return 0;
        }
        catch (NullReferenceException)
        {
            return target;
        }
    }

    // The operand evaluated first decides which catch runs.
    public static uint FirstFault(int left, int right, bool readsFirst)
    {
        try
        {
            return readsFirst
                ? Unsafe.NullRef<uint>() + (uint)(left / right)
                : (uint)(left / right) + Unsafe.NullRef<uint>();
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

    // A fault in a catch handler enters the handler around it.
    public static ulong FaultInCatch(int left, int right)
    {
        try
        {
            try
            {
                return (uint)(left / right);
            }
            catch (DivideByZeroException)
            {
                return Unsafe.NullRef<ulong>();
            }
        }
        catch (NullReferenceException)
        {
            return NullAccess;
        }
    }

    // A fault in a finally handler replaces the fault that the handler was unwinding.
    public static ulong FaultInFinally(int left, int right)
    {
        try
        {
            try
            {
                return (uint)(left / right);
            }
            finally
            {
                Unsafe.NullRef<ulong>() = 1;
            }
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

    // The handler reads how many steps the loop took.
    public static uint CountedSteps(int count, int divisor)
    {
        var steps = 0u;
        try
        {
            for (var index = 0; index < count; index++)
            {
                steps++;
                steps += (uint)(0 / (divisor - index));
            }
        }
        catch (DivideByZeroException)
        {
            return steps;
        }
        return 0;
    }
}

// 40,000 bytes, more than the offset up to which the JIT leaves the null test to the access.
[StructLayout(LayoutKind.Sequential, Size = 40_000)]
public struct FarPadding
{
    public ulong First;
}

public struct FarField
{
    public FarPadding Padding;
    public ulong Last;
}
