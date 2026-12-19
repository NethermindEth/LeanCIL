using Mono.Cecil;

namespace Nethermind.LeanCIL;

/// <summary>
/// <c>System.Int128</c> and the exact calls on it admitted by CIL/Extraction/WideIntegers.lean. A value is held as
/// its 16 little-endian bytes, the storage of a 128-bit vector, so it has no layout row and is not admitted as a field.
/// </summary>
internal static class WideIntegers
{
    internal const string Name = "System.Int128";
    const string Int128 = Name;

    static readonly HashSet<string> Calls = new(StringComparer.Ordinal)
    {
        $"{Int128} System.Math::BigMul(System.Int64,System.Int64)",
        $"{Int128} {Int128}::op_Addition({Int128},{Int128})",
        $"{Int128} {Int128}::op_Subtraction({Int128},{Int128})",
        $"{Int128} {Int128}::op_RightShift({Int128},System.Int32)",
        $"System.Int64 {Int128}::op_Explicit({Int128})",
        $"{Int128} {Int128}::op_Implicit(System.Int64)"
    };

    /// <summary>Whether <paramref name="type"/> is the runtime's <c>System.Int128</c>.</summary>
    internal static bool Is(TypeReference type) =>
        type is not TypeSpecification && type.FullName == Name && type.IsValueType &&
        RuntimeModels.ExactScope(type, PlatformAssemblies.SystemRuntime);

    /// <summary>Whether the call binds one of the modelled declarations by its exact signature and scope.</summary>
    internal static bool Admits(MethodReference reference, FeatureProfile profile)
    {
        if (reference.HasThis || reference.ExplicitThis ||
            !RuntimeModels.ExactScope(reference.DeclaringType, PlatformAssemblies.SystemRuntime)) return false;
        if (reference.HasGenericParameters || reference.CallingConvention != MethodCallingConvention.Default ||
            !Calls.Contains(reference.FullName)) return false;
        RuntimeModels.ValidateSignature(reference, profile.Architecture);
        return true;
    }
}
