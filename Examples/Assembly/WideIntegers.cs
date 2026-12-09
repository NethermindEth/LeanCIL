using System;

namespace Examples;

/// <summary>Signed 128-bit integer arithmetic as the divstep inverse of a prime field uses it.</summary>
public static class WideIntegers
{
    public static Int128 Product(long left, long right) => Math.BigMul(left, right);
    public static Int128 Add(Int128 left, Int128 right) => left + right;
    public static Int128 Subtract(Int128 left, Int128 right) => left - right;
    public static Int128 ShiftRight(Int128 value, int count) => value >> count;
    public static long Truncate(Int128 value) => long.CreateTruncating(value);
    public static long Explicit(Int128 value) => (long)value;
    public static Int128 Widen(long value) => value;

    /// <summary>The low limb and carry of a 62-bit limb combination, as one step of a divstep matrix product.</summary>
    public static long Combine(long u, long f, long v, long g, int bits)
    {
        Int128 sum = Math.BigMul(u, f) + Math.BigMul(v, g);
        sum >>= bits;
        return long.CreateTruncating(sum);
    }
}

/// <summary>Uses of <see cref="Int128"/> that extraction rejects.</summary>
public struct WideIntegerHolder
{
    public Int128 Value;
}

/// <summary>Each method uses <see cref="Int128"/> in a way extraction rejects.</summary>
public static unsafe class WideIntegerRejections
{
    public static int Size() => sizeof(Int128);
    public static Int128 Field(WideIntegerHolder holder) => holder.Value;
    public static Int128 Element(Int128[] values) => values[0];
    public static Int128 Pointer(Int128* value) => *value;
    public static Int128 Load(ref Int128 value) => value;
    public static Int128 Zero() => default;
    public static Int128 Multiply(Int128 left, Int128 right) => left * right;
    public static Int128 Checked(Int128 left, Int128 right) => checked(left + right);
    public static UInt128 Unsigned(ulong left, ulong right) => Math.BigMul(left, right);
}
