using Mono.Cecil;

namespace Nethermind.LeanCIL;

internal static class MethodReturns
{
    // The type a method returns at run time: an `init` accessor's void and a closed `ref readonly` reference lose
    // their modifiers. Identity spellings keep them; evidence does not.
    internal static TypeReference Runtime(TypeReference type) =>
        InitAccessors.Unwrap(type) ?? InReferences.ReadOnlyReturn(type) ?? type;
}
