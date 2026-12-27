namespace Nethermind.LeanCIL;

/// <summary>Limits for the default handler and the string it constructs.</summary>
internal static class InterpolationSize
{
    const int StringLimit = 0x3FFFFFDF;
    // At most 20 unsigned digits or 19 digits plus a sign of at most 13 UTF-16 units.
    const long UnitsPerHole = 32;

    internal static bool Fits(long literalUnits, int holes) =>
        literalUnits <= StringLimit - UnitsPerHole * holes;
}
