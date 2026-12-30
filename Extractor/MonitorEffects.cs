using Mono.Cecil;

namespace Nethermind.LeanCIL;

/// <summary>Only the lock acquisition and release signatures carry an opaque object through a static effect.</summary>
internal static class MonitorEffects
{
    const string Owner = "System.Threading.Monitor";
    const string Gate = "System.Object";
    static readonly TypeLevel MonitorOwner =
        new(MetadataName.OfText("System.Threading"), MetadataName.OfText("Monitor"));

    internal static bool Selects(string assembly, MethodSelector.Parsed signature) =>
        signature.Type == Owner && assembly == PlatformAssemblies.SystemThreading.ToDisplay() &&
        signature.Return == "System.Void" && (signature.Method, signature.Parameters) is
            ("Enter", [Gate, "System.Boolean&"]) or ("Exit", [Gate]);

    static bool RuntimeElement(TypeReference type, MetadataType expected) =>
        type.MetadataType == expected && PinnedAssemblies.Active?.Signatures.IsPrimitiveElement(type) == true &&
        RuntimeModels.ExactScope(type, PlatformAssemblies.SystemRuntime);

    internal static bool IsGate(TypeReference type) => RuntimeElement(type, MetadataType.Object);

    /// <summary>The MemberRef must use the runtime object and a plain, writable Boolean reference.</summary>
    internal static bool Matches(MethodReference reference)
    {
        var owner = reference.DeclaringType;
        if (owner.FullName != Owner || owner.IsValueType || owner is TypeSpecification ||
            !IdentityRows.TopLevelMatches(owner, MonitorOwner, PlatformAssemblies.SystemThreading) ||
            !RuntimeElement(reference.ReturnType, MetadataType.Void)) return false;
        return (reference.Name, reference.Parameters) switch
        {
            ("Exit", [var gate]) => IsGate(gate.ParameterType),
            ("Enter", [var gate, { ParameterType: ByReferenceType flag, IsIn: false }]) =>
                IsGate(gate.ParameterType) && RuntimeElement(flag.ElementType, MetadataType.Boolean),
            _ => false
        };
    }
}
