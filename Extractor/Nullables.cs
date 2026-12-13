using Mono.Cecil;

namespace Nethermind.LeanCIL;

// Nullable`1 over an integer or Boolean: CoreLib lays out `bool hasValue` then `T value` sequentially, so the value
// sits at its own width and the struct is twice that width.
internal static class Nullables
{
    internal static bool Is(TypeReference type) =>
        type is GenericInstanceType { ElementType.FullName: "System.Nullable`1", GenericArguments: [var argument] }
            nullable && RuntimeModels.ExactScope(nullable.ElementType, PlatformAssemblies.SystemRuntime) &&
        RuntimeModels.ExactScope(argument, PlatformAssemblies.SystemRuntime) &&
        argument.MetadataType is MetadataType.Boolean or MetadataType.Byte or MetadataType.SByte
            or MetadataType.Int16 or MetadataType.UInt16 or MetadataType.Int32 or MetadataType.UInt32
            or MetadataType.Int64 or MetadataType.UInt64;

    // hasValue and value with the instance's argument, checked against the resolved runtime definition.
    internal static MetadataValidation.InstanceField[] Fields(TypeReference type)
    {
        var nullable = (GenericInstanceType)type;
        var fields = RuntimeModels.CoreLibraryStructFields(nullable, "System.Nullable`1", 1, sequential: true);
        if (fields is not [{ Name: "hasValue", FieldType.FullName: "System.Boolean" },
                { Name: "value", FieldType: GenericParameter { Type: GenericParameterType.Type, Position: 0 } }])
            throw new InvalidDataException($"Unsupported aggregate layout: {type.FullName}");
        return [new(fields[0].Name, fields[0].FieldType, fields[0]),
            new(fields[1].Name, nullable.GenericArguments[0], fields[1])];
    }

    // The width of the value, which is also its offset.
    internal static int Width(TypeReference type) =>
        MetadataValidation.PrimitiveWidth(((GenericInstanceType)type).GenericArguments[0]);

    /// <summary>
    /// A modelled member of an integer or Boolean <c>Nullable&lt;T&gt;</c>: <c>get_HasValue</c>, <c>get_Value</c>,
    /// both <c>GetValueOrDefault</c> overloads, and the constructor, run in place by <c>call</c> or by <c>newobj</c>.
    /// </summary>
    internal static bool Member(MethodReference reference, bool constructs, string architecture)
    {
        if (!Is(reference.DeclaringType) || reference is GenericInstanceMethod || !reference.HasThis ||
            reference.ExplicitThis || reference.CallingConvention != MethodCallingConvention.Default) return false;
        static bool Element(TypeReference type) =>
            type is GenericParameter { Type: GenericParameterType.Type, Position: 0 };
        var parameters = reference.Parameters;
        var returns = reference.ReturnType;
        var shaped = reference.Name switch
        {
            ".ctor" => parameters is [var value] && Element(value.ParameterType) &&
                returns.MetadataType == MetadataType.Void,
            _ when constructs => false,
            "get_HasValue" => parameters.Count == 0 && returns.MetadataType == MetadataType.Boolean,
            "get_Value" => parameters.Count == 0 && Element(returns),
            "GetValueOrDefault" => Element(returns) && (parameters.Count == 0 ||
                parameters is [var fallback] && Element(fallback.ParameterType)),
            _ => false
        };
        if (!shaped) return false;
        RuntimeModels.ValidateSignature(reference, architecture);
        return true;
    }

    internal static MetadataValidation.AggregateInfo Layout(TypeReference type)
    {
        var fields = Fields(type);
        var width = Width(type);
        return new(2 * width, width, new Dictionary<string, int>
        {
            [fields[0].Definition.FullName] = 0, [fields[1].Definition.FullName] = width
        });
    }
}
