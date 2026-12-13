namespace InterfaceFixture;

/// <summary>A value-type set of limits whose members a constrained call reaches directly.</summary>
public struct FixedLimits : ILimits
{
    public int Size;
    public readonly bool IsEnabled => true;
    public readonly int MaxSize => Size;
    public readonly long Unstated() => 0;
}

public static class Rules
{
    /// <summary>The size limit when enabled, and zero otherwise.</summary>
    public static int SizeLimit(ILimits limits) => limits.IsEnabled ? limits.MaxSize : 0;

    /// <summary>Calls a member that has no assumed contract.</summary>
    public static long Unstated(ILimits limits) => limits.Unstated();

    /// <summary>Reads the limit through a constrained call on a type argument.</summary>
    public static int ConstrainedLimit<T>(ref T limits) where T : struct, ILimits => limits.MaxSize;

    /// <summary>The limit of a value-type set of limits, reached through a constrained call.</summary>
    public static int FixedLimit(ref FixedLimits limits) => ConstrainedLimit(ref limits);
}
