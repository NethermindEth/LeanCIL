using Mono.Cecil;

namespace Nethermind.LeanCIL;

/// <summary>
/// The exact <c>T.CreateTruncating&lt;S&gt;(S)</c> calls between primitive integer types admitted by
/// CIL/Extraction/TruncatingConversions.lean.
/// </summary>
internal static class TruncatingConversions
{
    static readonly HashSet<string> Calls = Build();

    /// <summary>Whether the call binds the generic declaration of its target type at an integer source type.</summary>
    internal static bool Admits(MethodReference reference, FeatureProfile profile)
    {
        if (reference is not GenericInstanceMethod { GenericArguments.Count: 1 } generic || generic.HasThis ||
            generic.ExplicitThis || generic.ElementMethod.GenericParameters.Count != 1 ||
            generic.ElementMethod.CallingConvention != MethodCallingConvention.Generic ||
            !Calls.Contains(generic.FullName) ||
            !RuntimeModels.ExactScope(generic.DeclaringType, PlatformAssemblies.SystemRuntime)) return false;
        RuntimeModels.ValidateSignature(reference, profile.Architecture);
        return true;
    }

    // System.Char declares no public CreateTruncating, so it is a source only. It reads as a 16-bit unsigned integer.
    static HashSet<string> Build()
    {
        var calls = new HashSet<string>(StringComparer.Ordinal);
        string[] sources = [.. RuntimeModels.MathIntegers.Select(integer => integer.Type), "System.Char"];
        foreach (var (target, _, _) in RuntimeModels.MathIntegers)
        foreach (var source in sources)
            calls.Add($"{target} {target}::CreateTruncating<{source}>(!!0)");
        return calls;
    }
}
