namespace Examples;

/// <summary>A generic-math truncating conversion between primitive integer types.</summary>
public static class TruncatingConversions
{
    public static long Reinterpret(ulong value) => long.CreateTruncating(value);
}

/// <summary>Truncating conversions whose source or target is not a modelled integer type.</summary>
public static class TruncatingConversionRejections
{
    public static long FromChar(char value) => long.CreateTruncating(value);
    public static double ToDouble(int value) => double.CreateTruncating(value);
    public static int FromDouble(double value) => int.CreateTruncating(value);
}
