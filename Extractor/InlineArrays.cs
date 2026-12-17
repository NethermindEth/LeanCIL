using Mono.Cecil;

namespace Nethermind.LeanCIL;

// [InlineArray(n)] repeats a struct's one instance field n times; CoreCLR sizes the struct as n times that field.
internal static class InlineArrays
{
    private const string Attribute = "System.Runtime.CompilerServices.InlineArrayAttribute";

    // The repeat count of an inline array struct, or null for a struct without the attribute.
    internal static int? Length(TypeDefinition type)
    {
        var attributes = type.CustomAttributes.Where(attribute => attribute.AttributeType.FullName == Attribute)
            .ToArray();
        if (attributes.Length == 0) return null;
        if (attributes is not [{ ConstructorArguments: [{ Value: int length }] } attribute] || length <= 0 ||
            !RuntimeModels.ExactScope(attribute.AttributeType, PlatformAssemblies.SystemRuntime))
            throw new InvalidDataException($"Unsupported inline array attribute: {type.FullName}");
        return length;
    }
}
