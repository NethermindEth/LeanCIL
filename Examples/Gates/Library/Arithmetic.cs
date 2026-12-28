namespace Fixture;

public static class Arithmetic
{
#if SUBTRACT
    public static ulong Add(ulong left, ulong right) => unchecked(left - right);
#else
    public static ulong Add(ulong left, ulong right) => unchecked(left + right);
#endif
}
