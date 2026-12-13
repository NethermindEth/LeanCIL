namespace InterfaceFixture;

/// <summary>A value-type specification whose members a constrained call reaches directly.</summary>
public struct FixedSpec : IReleaseSpec
{
    public int Size;
    public readonly bool IsEip155Enabled => true;
    public readonly int MaxCodeSize => Size;
    public readonly long Unstated() => 0;
}

public static class Rules
{
    /// <summary>The code size limit when EIP-155 is enabled, and zero otherwise.</summary>
    public static int CodeLimit(IReleaseSpec spec) => spec.IsEip155Enabled ? spec.MaxCodeSize : 0;

    /// <summary>Calls a member that has no assumed contract.</summary>
    public static long Unstated(IReleaseSpec spec) => spec.Unstated();

    /// <summary>Reads the limit through a constrained call on a type argument.</summary>
    public static int ConstrainedLimit<T>(ref T spec) where T : struct, IReleaseSpec => spec.MaxCodeSize;

    /// <summary>The limit of a value-type specification, reached through a constrained call.</summary>
    public static int FixedLimit(ref FixedSpec spec) => ConstrainedLimit(ref spec);
}
