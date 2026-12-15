using Mono.Cecil;

namespace Nethermind.LeanCIL;

// Lean records an `in` reference or a `ref readonly` return as a plain reference and an `init` accessor as a
// plain void method, so a sibling equal once those modifiers are erased would be indistinguishable in the certificate.
// C# never emits such modifier-only overloads.
internal static class ModifierTwins
{
    internal static void Reject(MethodDefinition method)
    {
        var definition = MethodSpecialization.Definition(method);
        var siblings = definition.DeclaringType.Methods.Where(other => other.Name == definition.Name).ToArray();
        if (siblings.Length < 2 || !siblings.Any(Modified)) return;
        var erased = Erased(definition);
        var twins = siblings.Where(other => Erased(other) == erased).ToArray();
        if (twins.Length > 1)
            throw new InvalidDataException("Ambiguous modifier-only twin: " +
                string.Join(" | ", twins.Select(twin => twin.FullName)) +
                "; the certificate cannot distinguish modifier-only overloads");
    }

    static bool Modified(MethodDefinition method) => InitAccessors.Is(method.ReturnType) ||
        InReferences.ReadOnlyReturn(method.ReturnType) is not null ||
        method.Parameters.Any(parameter => InReferences.Is(parameter.ParameterType));

    static StructuralSignatures.Signature Erased(MethodDefinition method) =>
        StructuralSignatures.Current.ErasedMethod(method);
}
